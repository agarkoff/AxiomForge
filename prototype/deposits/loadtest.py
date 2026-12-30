"""Concurrent end-to-end test of the platform-hidden concurrency and delivery.

Clients never send versions, expected versions or retry on conflicts: the
AxiomForge program has no optimistic locking and no outbox. The platform
serializes commands, makes idempotency keys safe and delivers declared Effects
through Kafka; this test verifies the observable guarantees under concurrency.
"""
from __future__ import annotations

import json
import os
import sys
import time
import urllib.error
import urllib.request
import uuid
from concurrent.futures import ThreadPoolExecutor

from kafka import KafkaProducer

KAFKA_BOOTSTRAP = os.environ.get("KAFKA_BOOTSTRAP", "kafka:9092")
KAFKA_TOPIC = os.environ.get("KAFKA_TOPIC", "deposit.events")


def payload_json(payload: dict) -> str:
    return json.dumps(payload, sort_keys=True, separators=(",", ":"))


API_URLS = [
    url.strip().rstrip("/")
    for url in os.environ.get(
        "API_URLS",
        "http://localhost:28081,http://localhost:28082,http://localhost:28083",
    ).split(",")
    if url.strip()
]


class Report:
    def __init__(self):
        self.failures: list[str] = []

    def check(self, condition: bool, message: str, details: str = "") -> None:
        status = "PASS" if condition else "FAIL"
        suffix = f" ({details})" if details else ""
        print(f"[{status}] {message}{suffix}", flush=True)
        if not condition:
            self.failures.append(message)


def request_json(api: str, method: str, path: str, body: dict | None = None, timeout=30):
    data = None
    headers = {}
    if body is not None:
        data = json.dumps(body).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(api + path, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        raw = err.read().decode("utf-8")
        try:
            parsed = json.loads(raw)
        except Exception:  # noqa: BLE001
            parsed = {"raw": raw}
        return err.code, parsed


def wait_for_apis(timeout=90):
    deadline = time.time() + timeout
    while time.time() < deadline:
        ok = []
        for api in API_URLS:
            try:
                code, _ = request_json(api, "GET", "/health", timeout=3)
                ok.append(code == 200)
            except Exception:  # noqa: BLE001
                ok.append(False)
        if all(ok):
            return
        time.sleep(0.5)
    raise RuntimeError(f"APIs are not ready: {API_URLS}")


def get_stats(api=None):
    code, body = request_json(api or API_URLS[0], "GET", "/stats")
    if code != 200:
        raise RuntimeError(f"stats failed: {code} {body}")
    return body


def wait_for_drain(timeout=90):
    deadline = time.time() + timeout
    last = None
    while time.time() < deadline:
        try:
            s = get_stats(API_URLS[0])
            last = s
            if (
                s["effects_pending"] == 0
                and s["processed_events"] == s["effects_sent"]
                and s["consumer_processed"] == s["effects_sent"]
                and s["projection_mismatches"] == 0
                and s["sequence_effect_mismatches"] == 0
                and s["contiguous_sequence_mismatches"] == 0
            ):
                return s
        except Exception as exc:  # noqa: BLE001
            last = repr(exc)
        time.sleep(0.5)
    raise RuntimeError(f"effects/projection did not drain: {last}")


def post_op(api, deposit_id, kind, op_id, amount=None):
    body = {"op_id": op_id, "kind": kind}
    if amount is not None:
        body["amount"] = amount
    return request_json(api, "POST", f"/deposits/{deposit_id}/ops", body)


def open_deposit(api, owner, amount, op_id):
    return request_json(
        api,
        "POST",
        "/deposits",
        {"owner": owner, "amount": amount, "op_id": op_id},
    )


def get_deposit(api, deposit_id):
    code, body = request_json(api, "GET", f"/deposits/{deposit_id}")
    if code != 200:
        raise RuntimeError(f"get deposit failed: {code} {body}")
    return body["deposit"]


def main():
    report = Report()
    run_id = uuid.uuid4().hex[:10]
    wait_for_apis()

    # Make sure earlier runs are fully propagated too.
    initial = get_stats(API_URLS[0])
    if (
        initial["effects_pending"] > 0
        or initial["processed_events"] != initial["effects_sent"]
    ):
        wait_for_drain()
    print(f"run={run_id} apis={API_URLS}", flush=True)

    # 1. Open a deposit through the verified domain program.
    code, opened = open_deposit(API_URLS[0], 42, 1000, f"{run_id}-open-a")
    report.check(code == 201, "open deposit returns 201", f"code={code} body={opened}")
    deposit_a = opened["deposit"]["id"]
    report.check(
        opened["deposit"] == {"id": deposit_a, "owner": 42, "balance": 1000, "status": 0}
        and set(opened["deposit"].keys()) == {"id", "owner", "balance", "status"}
        and opened["effect"]["event_type"] == "DEPOSIT_OPENED",
        "program state has no version or lock fields; Effect is DEPOSIT_OPENED",
        f"deposit={opened['deposit']} effect={opened['effect']}",
    )

    # 2. 24 concurrent withdrawals, with no version, lock or retry in clients.
    with ThreadPoolExecutor(max_workers=24) as pool:
        futures = [
            pool.submit(
                post_op,
                API_URLS[i % len(API_URLS)],
                deposit_a,
                "withdraw",
                f"{run_id}-withdraw-{i}",
                10,
            )
            for i in range(24)
        ]
        results = [f.result() for f in futures]
    ok_count = sum(1 for code, _ in results if code == 200)
    report.check(
        ok_count == 24,
        "24 concurrent withdrawals all apply without client retries or versions",
        f"200={ok_count}",
    )
    state = get_deposit(API_URLS[0], deposit_a)
    report.check(
        state["balance"] == 760 and state["status"] == 0,
        "no lost updates after concurrent withdrawals",
        str(state),
    )

    # 3. 60 concurrent mixed operations; platform serializes them transparently.
    ops = []
    expected_delta = 0
    for i in range(60):
        if i % 2 == 0:
            kind = "topup"
            amount = 5 + (i % 7)
            expected_delta += amount
        else:
            kind = "withdraw"
            amount = 1 + (i % 5)
            expected_delta -= amount
        ops.append((i, kind, amount, f"{run_id}-mix-{i}"))

    def run_op(index, kind, amount, op_id):
        return post_op(API_URLS[index % len(API_URLS)], deposit_a, kind, op_id, amount)

    started = time.time()
    with ThreadPoolExecutor(max_workers=24) as pool:
        futures = [pool.submit(run_op, *op) for op in ops]
        mix_results = [f.result() for f in futures]
    elapsed = time.time() - started
    mix_ok = sum(1 for code, _ in mix_results if code == 200)
    expected_balance = 760 + expected_delta
    state = get_deposit(API_URLS[0], deposit_a)
    report.check(
        mix_ok == 60 and state["balance"] == expected_balance,
        "60 concurrent mixed commands equal serialized history",
        f"ok={mix_ok} balance={state['balance']} expected={expected_balance} "
        f"elapsed={elapsed:.2f}s",
    )

    # 4. Same idempotency key sent concurrently from many replicas.
    dup_op_id = f"{run_id}-dup"
    balance_before_dup = state["balance"]
    with ThreadPoolExecutor(max_workers=16) as pool:
        futures = [
            pool.submit(
                post_op,
                API_URLS[i % len(API_URLS)],
                deposit_a,
                "topup",
                dup_op_id,
                7,
            )
            for i in range(16)
        ]
        dup_results = [f.result() for f in futures]
    dup_codes = [code for code, _ in dup_results]
    dup_balances = {(body.get("deposit") or {}).get("balance") for _, body in dup_results}
    dup_effects = {(body.get("effect") or {}).get("event_id") for _, body in dup_results}
    report.check(
        all(code == 200 for code in dup_codes)
        and dup_balances == {balance_before_dup + 7}
        and len(dup_effects) == 1,
        "duplicate op_id burst applies once and returns the same response",
        f"codes={sorted(set(dup_codes))} balances={dup_balances} effects={dup_effects}",
    )
    state = get_deposit(API_URLS[0], deposit_a)
    report.check(
        state["balance"] == balance_before_dup + 7,
        "duplicate burst changed balance exactly once",
        str(state),
    )

    # 5. Double-spend race: 20 concurrent withdrawals of 100 from a 150 deposit.
    code, opened_b = open_deposit(API_URLS[1], 77, 150, f"{run_id}-open-b")
    report.check(code == 201, "second deposit opens for double-spend test", f"code={code}")
    deposit_b = opened_b["deposit"]["id"]
    with ThreadPoolExecutor(max_workers=20) as pool:
        futures = [
            pool.submit(
                post_op,
                API_URLS[i % len(API_URLS)],
                deposit_b,
                "withdraw",
                f"{run_id}-spend-{i}",
                100,
            )
            for i in range(20)
        ]
        spend_results = [f.result() for f in futures]
    spend_ok = sum(1 for code, _ in spend_results if code == 200)
    spend_rejected = sum(
        1
        for code, body in spend_results
        if code == 422
        and body.get("error") == "rejected"
        and body.get("reason_code") == 2
    )
    state_b = get_deposit(API_URLS[0], deposit_b)
    report.check(
        spend_ok == 1 and spend_rejected == 19 and state_b["balance"] == 50,
        "concurrent withdrawals cannot double-spend the balance",
        f"200={spend_ok} rejected_insufficient={spend_rejected} state={state_b}",
    )

    # 6. Close withdraws remaining balance; domain rejection works afterwards.
    current = get_deposit(API_URLS[0], deposit_a)
    code, closed = post_op(
        API_URLS[1],
        deposit_a,
        "close",
        f"{run_id}-close",
    )
    report.check(
        code == 200
        and closed["deposit"]["status"] == 1
        and closed["deposit"]["balance"] == 0
        and closed["effect"]["event_type"] == "DEPOSIT_CLOSED"
        and closed["effect"]["amount"] == current["balance"],
        "close produces CLOSED effect and zero balance",
        f"code={code} body={closed}",
    )
    code, rejected = post_op(
        API_URLS[2],
        deposit_a,
        "topup",
        f"{run_id}-after-close",
        5,
    )
    report.check(
        code == 422
        and rejected.get("error") == "rejected"
        and rejected.get("reason_code") == 1,
        "operation after close is rejected by the verified program",
        f"code={code} body={rejected}",
    )

    # 7. Platform effect log drains to Kafka; consumer projection matches state.
    stats = wait_for_drain()
    report.check(
        stats["effects_pending"] == 0
        and stats["processed_events"] == stats["effects_sent"]
        and stats["projection_mismatches"] == 0,
        "declared Effects reach Kafka and projection equals source deposits",
        f"effects={stats['effects_total']} sent={stats['effects_sent']} "
        f"processed={stats['processed_events']} mismatches={stats['projection_mismatches']}",
    )

    # 8. Per-deposit event stream is contiguous and independently replayable.
    code, events_body = request_json(API_URLS[0], "GET", f"/deposits/{deposit_a}/events")
    events = events_body.get("events", [])
    sequences = [e["sequence"] for e in events]
    event_ids = [e["event_id"] for e in events]
    expected_effects_a = 1 + 24 + 60 + 1 + 1
    report.check(
        code == 200
        and len(events) == expected_effects_a
        and sequences == list(range(1, expected_effects_a + 1))
        and len(set(event_ids)) == len(event_ids)
        and all(e["sent"] for e in events),
        "one unique delivered event per applied domain transition",
        f"events={len(events)} expected={expected_effects_a}",
    )
    replay_balance = 0
    replay_status = 0
    replay_ok = True
    for event in events:
        etype = event["event_type"]
        amount = event["amount"]
        if etype == "DEPOSIT_OPENED":
            replay_balance = amount
            replay_status = 0
        elif etype == "DEPOSIT_TOPPED_UP":
            replay_balance += amount
        elif etype == "DEPOSIT_WITHDRAWN":
            replay_balance -= amount
        elif etype == "DEPOSIT_CLOSED":
            replay_ok = replay_ok and amount == replay_balance
            replay_balance = 0
            replay_status = 1
        replay_ok = replay_ok and replay_balance == event["payload"]["balance"]
    report.check(
        replay_ok and replay_balance == 0 and replay_status == 1,
        "event stream replays to the same final deposit state",
        f"replay_balance={replay_balance} replay_status={replay_status}",
    )

    # 9. At-least-once delivery: replay a Kafka message; platform deduplicates.
    before = get_stats(API_URLS[0])
    original = events[0]
    producer = KafkaProducer(
        bootstrap_servers=KAFKA_BOOTSTRAP,
        acks="all",
        key_serializer=lambda key: str(key).encode("utf-8"),
        value_serializer=lambda value: value.encode("utf-8"),
    )
    producer.send(
        KAFKA_TOPIC,
        key=str(original["payload"]["aggregate_id"]),
        value=payload_json(original["payload"]),
    ).get(timeout=10)
    producer.flush(timeout=5)
    producer.close()

    after = before
    deadline = time.time() + 30
    while time.time() < deadline:
        after = get_stats(API_URLS[0])
        if after["consumer_duplicates"] >= before["consumer_duplicates"] + 1:
            break
        time.sleep(0.2)
    report.check(
        after["consumer_duplicates"] == before["consumer_duplicates"] + 1
        and after["processed_events"] == before["processed_events"]
        and after["projection_mismatches"] == 0,
        "duplicate Kafka delivery is deduplicated without changing projection",
        f"duplicates {before['consumer_duplicates']}->{after['consumer_duplicates']} "
        f"processed {before['processed_events']}->{after['processed_events']}",
    )

    final = after
    print(
        json.dumps(
            {
                "run_id": run_id,
                "deposits": {"a": deposit_a, "b": deposit_b},
                "stats": {
                    "deposits": final["deposits"],
                    "operations": final["operations"],
                    "effects_total": final["effects_total"],
                    "effects_sent": final["effects_sent"],
                    "effects_pending": final["effects_pending"],
                    "processed_events": final["processed_events"],
                    "consumer_deliveries": final["consumer_deliveries"],
                    "consumer_duplicates": final["consumer_duplicates"],
                    "projection_mismatches": final["projection_mismatches"],
                },
            },
            indent=2,
            sort_keys=True,
        ),
        flush=True,
    )
    if report.failures:
        print(f"FAILED: {len(report.failures)} check(s): {report.failures}", flush=True)
        sys.exit(1)
    print("ALL CHECKS PASSED", flush=True)


if __name__ == "__main__":
    main()
