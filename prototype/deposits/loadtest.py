"""Concurrent end-to-end test of the 6b.1 service binaries.

The deposit aggregate and its projection are compiled AxiomForge services.
The support library owns PostgreSQL storage, idempotency, the transactional
outbox, Kafka delivery and duplicate suppression. Clients never send versions
or retries on conflicts: the verified handlers only describe the domain.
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

API_URLS = [
    url.strip().rstrip("/")
    for url in os.environ.get(
        "API_URLS",
        "http://localhost:28081,http://localhost:28082,http://localhost:28083",
    ).split(",")
    if url.strip()
]
PROJECTION_API = os.environ.get("PROJECTION_API_URL", "http://localhost:28084").rstrip("/")


class Report:
    def __init__(self) -> None:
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


def wait_for_apis(timeout=90) -> None:
    deadline = time.time() + timeout
    urls = API_URLS + [PROJECTION_API]
    while time.time() < deadline:
        ready = []
        for url in urls:
            try:
                code, _ = request_json(url, "GET", "/health", timeout=3)
                ready.append(code == 200)
            except Exception:  # noqa: BLE001
                ready.append(False)
        if all(ready):
            return
        time.sleep(0.5)
    raise RuntimeError(f"APIs are not ready: {urls}")


def invoke(api: str, key: int, event: dict, op_id: str | None = None):
    body: dict = {"key": key, "event": event}
    if op_id is not None:
        body["op_id"] = op_id
    return request_json(api, "POST", "/invoke", body)


def get_state(api: str, key: int):
    code, body = request_json(api, "GET", f"/state/{key}")
    if code != 200:
        raise RuntimeError(f"state failed: {code} {body}")
    return body.get("state")


def get_stats(api: str):
    code, body = request_json(api, "GET", "/stats")
    if code != 200:
        raise RuntimeError(f"stats failed: {code} {body}")
    return body


def get_events(api: str):
    code, body = request_json(api, "GET", "/events")
    if code != 200:
        raise RuntimeError(f"events failed: {code} {body}")
    return body.get("events", [])


def effect_name_and_args(response: dict) -> tuple[str, list]:
    effects = response.get("effects") or []
    if not effects:
        return "", []
    item = effects[0]
    if not isinstance(item, dict) or len(item) != 1:
        return "", []
    name, args = next(iter(item.items()))
    return name, args if isinstance(args, list) else []


def is_rejection(body: dict, reason: str) -> bool:
    reply = body.get("reply") or {}
    return reply.get("body") == reason and not body.get("effect_ids")


def wait_for_drain(timeout=90):
    deadline = time.time() + timeout
    last = None
    while time.time() < deadline:
        try:
            source = get_stats(API_URLS[0])
            projection = get_stats(PROJECTION_API)
            last = (source, projection)
            if (
                source["effects_pending"] == 0
                and projection["consumer_processed"] >= source["effects_sent"]
            ):
                return source, projection
        except Exception as exc:  # noqa: BLE001
            last = repr(exc)
        time.sleep(0.3)
    raise RuntimeError(f"effects/projection did not drain: {last}")


def wait_for_projection(keys: list[int], timeout=60) -> None:
    deadline = time.time() + timeout
    last = None
    while time.time() < deadline:
        try:
            mismatches = {}
            for key in keys:
                source_state = get_state(API_URLS[0], key)
                projected_state = get_state(PROJECTION_API, key)
                if source_state != projected_state:
                    mismatches[key] = (source_state, projected_state)
            last = mismatches
            if not mismatches:
                return
        except Exception as exc:  # noqa: BLE001
            last = repr(exc)
        time.sleep(0.2)
    raise RuntimeError(f"projection did not converge: {last}")


def main() -> None:
    report = Report()
    run_id = uuid.uuid4().hex[:10]
    seed = uuid.uuid4().int % 1_000_000_000 + 10_000
    key_a = seed
    key_b = seed + 1
    wait_for_apis()

    # Let earlier runs finish before capturing the baseline stats.
    before_source, _ = wait_for_drain()
    before_projection = get_stats(PROJECTION_API)
    print(f"run={run_id} keys=({key_a},{key_b}) apis={API_URLS}", flush=True)

    # 1. Open a deposit through the verified domain handler.
    code, opened = invoke(
        API_URLS[0], key_a, {"Open": [42, 1000]}, f"{run_id}-open-a"
    )
    state_a = opened.get("state") or {}
    report.check(
        code == 200
        and opened.get("status") == "applied"
        and state_a == {"owner": 42, "balance": 1000, "status": 0}
        and "version" not in state_a
        and effect_name_and_args(opened) == ("Opened", [42, 1000]),
        "open deposit: verified handler state has no version/lock fields and emits Opened",
        f"code={code} body={opened}",
    )

    # 2. 24 concurrent withdrawals, with no version, lock or retry in clients.
    with ThreadPoolExecutor(max_workers=24) as pool:
        futures = [
            pool.submit(
                invoke,
                API_URLS[i % len(API_URLS)],
                key_a,
                {"Withdraw": [10]},
                f"{run_id}-withdraw-{i}",
            )
            for i in range(24)
        ]
        results = [f.result() for f in futures]
    ok_count = sum(
        1
        for code, body in results
        if code == 200
        and body.get("status") == "applied"
        and effect_name_and_args(body) == ("Withdrawn", [42, 10])
    )
    report.check(
        ok_count == 24,
        "24 concurrent withdrawals all apply without client retries or versions",
        f"applied={ok_count}",
    )
    state = get_state(API_URLS[0], key_a)
    report.check(
        state == {"owner": 42, "balance": 760, "status": 0},
        "no lost updates after concurrent withdrawals",
        str(state),
    )

    # 3. 60 concurrent mixed operations; the library serializes them.
    ops = []
    expected_delta = 0
    for i in range(60):
        if i % 2 == 0:
            kind = "topup"
            amount = 5 + (i % 7)
            expected_delta += amount
            event = {"TopUp": [amount]}
        else:
            kind = "withdraw"
            amount = 1 + (i % 5)
            expected_delta -= amount
            event = {"Withdraw": [amount]}
        ops.append((i, kind, amount, f"{run_id}-mix-{i}", event))

    def run_op(item):
        index, kind, amount, op_id, event = item
        return invoke(API_URLS[index % len(API_URLS)], key_a, event, op_id)

    started = time.time()
    with ThreadPoolExecutor(max_workers=24) as pool:
        mix_results = list(pool.map(run_op, ops))
    elapsed = time.time() - started
    mix_ok = sum(1 for code, body in mix_results if code == 200 and body.get("status") == "applied")
    expected_balance = 760 + expected_delta
    state = get_state(API_URLS[0], key_a)
    report.check(
        mix_ok == 60 and state["balance"] == expected_balance,
        "60 concurrent mixed commands equal serialized history",
        f"ok={mix_ok} balance={state['balance']} expected={expected_balance} elapsed={elapsed:.2f}s",
    )

    # 4. Same idempotency key sent concurrently from many replicas.
    dup_op_id = f"{run_id}-dup"
    balance_before_dup = state["balance"]
    with ThreadPoolExecutor(max_workers=16) as pool:
        futures = [
            pool.submit(
                invoke,
                API_URLS[i % len(API_URLS)],
                key_a,
                {"TopUp": [7]},
                dup_op_id,
            )
            for i in range(16)
        ]
        dup_results = [f.result() for f in futures]
    dup_codes = [code for code, _ in dup_results]
    dup_balances = {(body.get("state") or {}).get("balance") for _, body in dup_results}
    dup_effect_ids = {
        tuple(body.get("effect_ids") or []) for _, body in dup_results
    }
    applied_dup = sum(1 for _, body in dup_results if body.get("status") == "applied")
    replayed_dup = sum(1 for _, body in dup_results if body.get("status") == "replayed")
    report.check(
        all(code == 200 for code in dup_codes)
        and applied_dup == 1
        and replayed_dup == 15
        and dup_balances == {balance_before_dup + 7}
        and len(dup_effect_ids) == 1,
        "duplicate op_id burst applies once and returns the same response",
        f"codes={sorted(set(dup_codes))} applied={applied_dup} replayed={replayed_dup} "
        f"balances={dup_balances} effect_ids={dup_effect_ids}",
    )
    state = get_state(API_URLS[0], key_a)
    report.check(
        state["balance"] == balance_before_dup + 7,
        "duplicate burst changed balance exactly once",
        str(state),
    )

    # 5. Double-spend race: 20 concurrent withdrawals of 100 from a 150 deposit.
    code, opened_b = invoke(
        API_URLS[1], key_b, {"Open": [77, 150]}, f"{run_id}-open-b"
    )
    report.check(
        code == 200
        and opened_b.get("status") == "applied"
        and (opened_b.get("state") or {}).get("balance") == 150,
        "second deposit opens for double-spend test",
        f"code={code} body={opened_b}",
    )
    with ThreadPoolExecutor(max_workers=20) as pool:
        futures = [
            pool.submit(
                invoke,
                API_URLS[i % len(API_URLS)],
                key_b,
                {"Withdraw": [100]},
                f"{run_id}-spend-{i}",
            )
            for i in range(20)
        ]
        spend_results = [f.result() for f in futures]
    spend_ok = sum(
        1
        for code, body in spend_results
        if code == 200
        and body.get("status") == "applied"
        and effect_name_and_args(body) == ("Withdrawn", [77, 100])
    )
    spend_rejected = sum(
        1 for code, body in spend_results if code == 200 and is_rejection(body, "insufficient_funds")
    )
    state_b = get_state(API_URLS[0], key_b)
    report.check(
        spend_ok == 1 and spend_rejected == 19 and state_b == {"owner": 77, "balance": 50, "status": 0},
        "concurrent withdrawals cannot double-spend the balance",
        f"ok={spend_ok} rejected_insufficient={spend_rejected} state={state_b}",
    )

    # 6. Close withdraws remaining balance; domain rejection works afterwards.
    current = get_state(API_URLS[0], key_a)
    code, closed = invoke(API_URLS[1], key_a, {"Close": []}, f"{run_id}-close")
    report.check(
        code == 200
        and (closed.get("state") or {}).get("status") == 1
        and (closed.get("state") or {}).get("balance") == 0
        and effect_name_and_args(closed) == ("Closed", [42, current["balance"]]),
        "close produces Closed effect and zero balance",
        f"code={code} body={closed}",
    )
    code, rejected = invoke(
        API_URLS[2], key_a, {"TopUp": [5]}, f"{run_id}-after-close"
    )
    report.check(
        code == 200 and is_rejection(rejected, "deposit_closed"),
        "operation after close is rejected by the verified program",
        f"code={code} body={rejected}",
    )

    # 7. Platform effect log drains through Kafka; the verified projection matches.
    source_stats, projection_stats = wait_for_drain()
    wait_for_projection([key_a, key_b])
    report.check(
        source_stats["effects_pending"] == 0
        and projection_stats["consumer_processed"] > before_projection["consumer_processed"],
        "declared Effects reach Kafka and the verified projection converges",
        f"effects={source_stats['effects_total']} sent={source_stats['effects_sent']} "
        f"projected={projection_stats['consumer_processed']}",
    )

    # 8. Per-deposit event stream is unique, ordered and independently replayable.
    events = [e for e in get_events(API_URLS[0]) if str(e.get("key")) == str(key_a)]
    sequences = [e["sequence"] for e in events]
    event_ids = [e["id"] for e in events]
    expected_effects_a = 1 + 24 + 60 + 1 + 1
    replay_balance = 0
    replay_status = 0
    replay_ok = True
    for event in events:
        name, args = effect_name_and_args({"effects": [event["effect"]]})
        if name == "Opened":
            replay_ok = replay_ok and args[0] == 42
            replay_balance = args[1]
            replay_status = 0
        elif name == "ToppedUp":
            replay_ok = replay_ok and args[0] == 42
            replay_balance += args[1]
        elif name == "Withdrawn":
            replay_ok = replay_ok and args[0] == 42
            replay_balance -= args[1]
        elif name == "Closed":
            replay_ok = replay_ok and args[0] == 42 and args[1] == replay_balance
            replay_balance = 0
            replay_status = 1
        else:
            replay_ok = False
    source_state_a = get_state(API_URLS[0], key_a)
    report.check(
        len(events) == expected_effects_a
        and sequences == sorted(set(sequences))
        and len(set(event_ids)) == len(event_ids)
        and all(e["sent"] for e in events)
        and replay_ok
        and replay_balance == source_state_a["balance"]
        and replay_status == source_state_a["status"],
        "one unique delivered event per applied domain transition; stream replays to state",
        f"events={len(events)} expected={expected_effects_a} replay_balance={replay_balance} "
        f"replay_status={replay_status} state={source_state_a}",
    )

    # 9. At-least-once delivery: replay a Kafka envelope; the platform deduplicates.
    p_before = get_stats(PROJECTION_API)
    state_before = get_state(PROJECTION_API, key_a)
    original = events[0]
    envelope = {
        "effect_id": original["id"],
        "key": str(key_a),
        "sequence": original["sequence"],
        "effect": original["effect"],
    }
    producer = KafkaProducer(
        bootstrap_servers=KAFKA_BOOTSTRAP,
        acks="all",
        key_serializer=lambda key: str(key).encode("utf-8"),
        value_serializer=lambda value: value.encode("utf-8"),
    )
    producer.send(
        KAFKA_TOPIC,
        key=str(key_a),
        value=json.dumps(envelope, separators=(",", ":")),
    ).get(timeout=10)
    producer.flush(timeout=5)
    producer.close()

    p_after = p_before
    deadline = time.time() + 30
    while time.time() < deadline:
        p_after = get_stats(PROJECTION_API)
        if p_after["consumer_duplicates"] >= p_before["consumer_duplicates"] + 1:
            break
        time.sleep(0.2)
    state_after = get_state(PROJECTION_API, key_a)
    report.check(
        p_after["consumer_duplicates"] >= p_before["consumer_duplicates"] + 1
        and p_after["consumer_processed"] == p_before["consumer_processed"]
        and p_after["operations"] == p_before["operations"]
        and state_after == state_before,
        "duplicate Kafka delivery is deduplicated without changing projection",
        f"duplicates {p_before['consumer_duplicates']}->{p_after['consumer_duplicates']} "
        f"processed {p_before['consumer_processed']}->{p_after['consumer_processed']} "
        f"state_equal={state_after == state_before}",
    )

    final_source = get_stats(API_URLS[0])
    print(
        json.dumps(
            {
                "run_id": run_id,
                "keys": [key_a, key_b],
                "source_stats": {
                    "operations": final_source["operations"],
                    "effects_total": final_source["effects_total"],
                    "effects_sent": final_source["effects_sent"],
                    "effects_pending": final_source["effects_pending"],
                },
                "projection_stats": {
                    "operations": p_after["operations"],
                    "consumer_deliveries": p_after["consumer_deliveries"],
                    "consumer_duplicates": p_after["consumer_duplicates"],
                    "consumer_processed": p_after["consumer_processed"],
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
