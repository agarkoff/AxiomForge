"""Concurrent smoke/load test for the file-backed 6b.1 service binaries.

This profile needs no PostgreSQL or Kafka: several API processes share one
`AXIOM_SERVICE_DATA` file through the support library's file lock, and the
publisher delivers declared Effects to an append-only JSONL sink. It verifies
concurrency, cross-replica idempotency, domain rejections, durable file storage,
effect delivery and replayability of the emitted Effect stream.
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

API_URLS = [
    url.strip().rstrip("/")
    for url in os.environ.get(
        "API_URLS",
        "http://localhost:28181,http://localhost:28182,http://localhost:28183",
    ).split(",")
    if url.strip()
]
EFFECT_SINK_FILE = os.environ.get("EFFECT_SINK_FILE", "/data/effects.jsonl")
STORE_FILE = os.environ.get("STORE_FILE", "/data/deposit-store.json")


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
    while time.time() < deadline:
        ready = []
        for url in API_URLS:
            try:
                code, body = request_json(url, "GET", "/health", timeout=3)
                ready.append(
                    code == 200
                    and body.get("ok") is True
                    and body.get("service") == "DepositService"
                )
            except Exception:  # noqa: BLE001
                ready.append(False)
        if all(ready):
            return
        time.sleep(0.5)
    raise RuntimeError(f"file service APIs are not ready: {API_URLS}")


def get_stats(api: str) -> dict:
    code, body = request_json(api, "GET", "/stats")
    if code != 200:
        raise RuntimeError(f"stats failed: {code} {body}")
    return body


def get_state(api: str, key: int):
    code, body = request_json(api, "GET", f"/state/{key}")
    if code != 200:
        raise RuntimeError(f"state failed for {key}: {code} {body}")
    return body.get("state")


def get_events(api: str) -> list[dict]:
    code, body = request_json(api, "GET", "/events")
    if code != 200:
        raise RuntimeError(f"events failed: {code} {body}")
    return body.get("events", [])


def invoke(api: str, key: int, event: dict, op_id: str | None = None):
    body: dict = {"key": key, "event": event}
    if op_id is not None:
        body["op_id"] = op_id
    return request_json(api, "POST", "/invoke", body)


def effect_name_and_args(body: dict) -> tuple[str, list]:
    effects = body.get("effects") or []
    if len(effects) != 1 or not isinstance(effects[0], dict) or len(effects[0]) != 1:
        return "", []
    name, args = next(iter(effects[0].items()))
    return name, args if isinstance(args, list) else []


def is_applied(body: dict, name: str, args: list) -> bool:
    effect_name, effect_args = effect_name_and_args(body)
    return (
        body.get("status") == "applied"
        and body.get("reply") is None
        and effect_name == name
        and effect_args == args
        and len(body.get("effect_ids") or []) == 1
    )


def is_rejection(body: dict, reason: str) -> bool:
    reply = body.get("reply") or {}
    return reply.get("body") == reason and not (body.get("effect_ids") or [])


def wait_for_no_pending(timeout=90) -> dict:
    deadline = time.time() + timeout
    last = None
    while time.time() < deadline:
        try:
            stats = get_stats(API_URLS[0])
            last = stats
            if stats.get("effects_pending") == 0:
                return stats
        except Exception as exc:  # noqa: BLE001
            last = repr(exc)
        time.sleep(0.2)
    raise RuntimeError(f"effects did not drain: {last}")


def allocate_key(api: str) -> int:
    for _ in range(100):
        key = int.from_bytes(os.urandom(6), "big") + 10_000_000_000
        code, body = request_json(api, "GET", f"/state/{key}")
        if code == 200 and body.get("state") is None:
            return key
    raise RuntimeError("cannot allocate a fresh deposit key")


def read_sink_entries(timeout=60) -> list[dict]:
    deadline = time.time() + timeout
    last_error = None
    while time.time() < deadline:
        try:
            with open(EFFECT_SINK_FILE, "r", encoding="utf-8") as file:
                lines = [line.strip() for line in file if line.strip()]
            return [json.loads(line) for line in lines]
        except Exception as exc:  # noqa: BLE001
            last_error = exc
            time.sleep(0.2)
    raise RuntimeError(f"cannot read effect sink {EFFECT_SINK_FILE}: {last_error}")


def wait_for_sink_effects(expected_ids: set[str], timeout=60) -> list[dict]:
    deadline = time.time() + timeout
    last_seen: set[str] = set()
    while time.time() < deadline:
        try:
            entries = read_sink_entries(timeout=5)
            keys = {str(entry.get("effect_id")) for entry in entries}
            last_seen = expected_ids - keys
            if not last_seen:
                return entries
        except Exception:  # noqa: BLE001
            pass
        time.sleep(0.2)
    raise RuntimeError(f"effect sink is missing {len(last_seen)} effect(s): {sorted(last_seen)[:5]}")


def replay_events(events: list[dict], owner: int) -> tuple[bool, int, int]:
    balance = 0
    status = 0
    ok = True
    for event in events:
        name, args = effect_name_and_args({"effects": [event.get("effect")]})
        if name == "Opened" and len(args) == 2 and args[0] == owner:
            balance = args[1]
            status = 0
        elif name == "ToppedUp" and len(args) == 2 and args[0] == owner:
            ok = ok and status == 0
            balance += args[1]
        elif name == "Withdrawn" and len(args) == 2 and args[0] == owner:
            ok = ok and status == 0 and args[1] <= balance
            balance -= args[1]
        elif name == "Closed" and len(args) == 2 and args[0] == owner:
            ok = ok and status == 0 and args[1] == balance
            balance = 0
            status = 1
        else:
            ok = False
    return ok, balance, status


def main() -> None:
    report = Report()
    run_id = uuid.uuid4().hex[:10]
    wait_for_apis()
    before = wait_for_no_pending()
    key_a = allocate_key(API_URLS[0])
    key_b = allocate_key(API_URLS[0])
    print(
        f"run={run_id} backend=file keys=({key_a},{key_b}) apis={API_URLS}",
        flush=True,
    )

    # 1. Open a deposit through the verified service handler.
    code, opened = invoke(API_URLS[0], key_a, {"Open": [42, 1000]}, f"{run_id}-open-a")
    report.check(
        code == 200
        and opened.get("state") == {"owner": 42, "balance": 1000, "status": 0}
        and is_applied(opened, "Opened", [42, 1000]),
        "open deposit: verified state has no version/lock fields and emits Opened",
        f"code={code} body={opened}",
    )

    # 2. 24 concurrent withdrawals over three API processes sharing one file.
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
    applied = sum(1 for code, body in results if code == 200 and is_applied(body, "Withdrawn", [42, 10]))
    report.check(
        applied == 24,
        "24 concurrent withdrawals apply exactly once each across replicas",
        f"applied={applied}",
    )
    state_a = get_state(API_URLS[0], key_a)
    report.check(
        state_a == {"owner": 42, "balance": 760, "status": 0},
        "file lock serializes concurrent updates without lost updates",
        str(state_a),
    )

    # 3. 60 concurrent mixed operations.
    ops = []
    expected_delta = 0
    for i in range(60):
        if i % 2 == 0:
            amount = 5 + (i % 7)
            expected_delta += amount
            event = {"TopUp": [amount]}
        else:
            amount = 1 + (i % 5)
            expected_delta -= amount
            event = {"Withdraw": [amount]}
        ops.append((i, f"{run_id}-mix-{i}", event))

    def run_op(item):
        index, op_id, event = item
        return invoke(API_URLS[index % len(API_URLS)], key_a, event, op_id)

    started = time.time()
    with ThreadPoolExecutor(max_workers=24) as pool:
        mix_results = list(pool.map(run_op, ops))
    elapsed = time.time() - started
    mix_ok = sum(1 for code, body in mix_results if code == 200 and body.get("status") == "applied")
    expected_balance = 760 + expected_delta
    state_a = get_state(API_URLS[0], key_a)
    report.check(
        mix_ok == 60 and state_a["balance"] == expected_balance,
        "60 concurrent mixed commands equal serialized history",
        f"ok={mix_ok} balance={state_a['balance']} expected={expected_balance} "
        f"elapsed={elapsed:.2f}s",
    )

    # 4. Same op_id sent concurrently to three replicas.
    dup_op_id = f"{run_id}-dup"
    balance_before_dup = state_a["balance"]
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
    dup_ok = all(code == 200 for code, _ in dup_results)
    applied_dup = sum(1 for _, body in dup_results if body.get("status") == "applied")
    replayed_dup = sum(1 for _, body in dup_results if body.get("status") == "replayed")
    dup_balances = {(body.get("state") or {}).get("balance") for _, body in dup_results}
    dup_effect_ids = {tuple(body.get("effect_ids") or []) for _, body in dup_results}
    report.check(
        dup_ok
        and applied_dup == 1
        and replayed_dup == 15
        and dup_balances == {balance_before_dup + 7}
        and len(dup_effect_ids) == 1,
        "duplicate op_id burst applies once and replays the stored answer",
        f"applied={applied_dup} replayed={replayed_dup} balances={dup_balances} "
        f"effect_ids={dup_effect_ids}",
    )
    state_a = get_state(API_URLS[0], key_a)
    report.check(
        state_a["balance"] == balance_before_dup + 7,
        "duplicate burst changed balance exactly once",
        str(state_a),
    )

    # 5. Double-spend race on a second deposit.
    code, opened_b = invoke(API_URLS[1], key_b, {"Open": [77, 150]}, f"{run_id}-open-b")
    report.check(
        code == 200 and is_applied(opened_b, "Opened", [77, 150]),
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
    spend_ok = sum(1 for code, body in spend_results if code == 200 and is_applied(body, "Withdrawn", [77, 100]))
    spend_rejected = sum(
        1 for code, body in spend_results if code == 200 and is_rejection(body, "insufficient_funds")
    )
    state_b = get_state(API_URLS[0], key_b)
    report.check(
        spend_ok == 1 and spend_rejected == 19 and state_b == {"owner": 77, "balance": 50, "status": 0},
        "concurrent withdrawals cannot double-spend the balance",
        f"ok={spend_ok} rejected_insufficient={spend_rejected} state={state_b}",
    )

    # 6. Close and reject a later operation.
    current = get_state(API_URLS[0], key_a)
    code, closed = invoke(API_URLS[1], key_a, {"Close": []}, f"{run_id}-close")
    report.check(
        code == 200
        and (closed.get("state") or {}) == {"owner": 42, "balance": 0, "status": 1}
        and is_applied(closed, "Closed", [42, current["balance"]]),
        "close produces Closed effect and zero balance",
        f"code={code} body={closed}",
    )
    code, rejected = invoke(API_URLS[2], key_a, {"TopUp": [5]}, f"{run_id}-after-close")
    report.check(
        code == 200 and is_rejection(rejected, "deposit_closed"),
        "operation after close is rejected by the verified handler",
        f"code={code} body={rejected}",
    )

    # 7. Shared state must be identical from every replica.
    final_a = get_state(API_URLS[0], key_a)
    final_b = get_state(API_URLS[0], key_b)
    replica_states_ok = all(
        get_state(url, key_a) == final_a and get_state(url, key_b) == final_b
        for url in API_URLS
    )
    report.check(
        replica_states_ok,
        "all three file-backed replicas observe the same aggregate state",
        f"a={final_a} b={final_b}",
    )

    # 8. Effects are delivered to the shared file sink exactly once.
    stats = wait_for_no_pending()
    events_all = get_events(API_URLS[0])
    events_a = [event for event in events_all if str(event.get("key")) == str(key_a)]
    events_b = [event for event in events_all if str(event.get("key")) == str(key_b)]
    expected_a = 1 + 24 + 60 + 1 + 1
    report.check(
        len(events_a) == expected_a
        and len(events_b) == 2
        and all(event.get("sent") for event in events_a + events_b),
        "outbox has one sent effect per applied transition",
        f"events_a={len(events_a)} expected={expected_a} events_b={len(events_b)}",
    )
    expected_ids = {event["id"] for event in events_a + events_b}
    sink_entries = wait_for_sink_effects(expected_ids)
    sink_for_run = [
        entry
        for entry in sink_entries
        if str(entry.get("key")) in {str(key_a), str(key_b)}
    ]
    sink_ids = [entry.get("effect_id") for entry in sink_for_run]
    report.check(
        len(sink_for_run) == len(expected_ids)
        and len(set(sink_ids)) == len(sink_ids)
        and set(sink_ids) == expected_ids,
        "publisher delivered every Effect to the file sink exactly once",
        f"sink={len(sink_for_run)} expected={len(expected_ids)} unique={len(set(sink_ids))}",
    )

    # 9. Event stream replays to the final aggregate state.
    replay_ok, replay_balance, replay_status = replay_events(events_a, 42)
    report.check(
        replay_ok and replay_balance == final_a["balance"] and replay_status == final_a["status"],
        "emitted Effect stream replays to the same final deposit state",
        f"ok={replay_ok} replay_balance={replay_balance} replay_status={replay_status} "
        f"state={final_a}",
    )

    # 10. Inspect the persisted file store.
    store_ok = False
    store_details = ""
    try:
        with open(STORE_FILE, "r", encoding="utf-8") as file:
            store = json.load(file)
        aggregates = store.get("aggregates") or {}
        store_ok = (
            store.get("version") == 1
            and str(key_a) in aggregates
            and str(key_b) in aggregates
            and aggregates[str(key_a)] == final_a
            and aggregates[str(key_b)] == final_b
            and not any(
                not entry.get("sent", False)
                for entry in (store.get("outbox") or [])
            )
        )
        store_details = f"version={store.get('version')} aggregates={len(aggregates)}"
    except Exception as exc:  # noqa: BLE001
        store_details = repr(exc)
    report.check(store_ok, "AXIOM_SERVICE_DATA contains durable state and sent outbox", store_details)

    final = get_stats(API_URLS[0])
    print(
        json.dumps(
            {
                "run_id": run_id,
                "backend": "file",
                "keys": [key_a, key_b],
                "stats": {
                    "operations_delta": final["operations"] - before["operations"],
                    "effects_total_delta": final["effects_total"] - before["effects_total"],
                    "effects_pending": final["effects_pending"],
                    "effects_sent_delta": final["effects_sent"] - before["effects_sent"],
                    "effect_delivery_failures_delta": final["effect_delivery_failures"]
                    - before["effect_delivery_failures"],
                    "arena_peak_live": final.get("arena_peak_live"),
                },
                "sink_effects_for_run": len(sink_for_run),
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
