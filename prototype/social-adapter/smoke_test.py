"""Smoke/contract test for the AxiomForge social-adapter domain core.

Starts the compiled native service binary (`social_core.exe` / `social_core`)
with the file backend and drives the application state machine through the
public HTTP API (`POST /invoke`).  It verifies only the pure domain core; it
does not replace the emulator races, because Kafka/PostgreSQL/S3/HTTP file
storage are outside the current language/runtime (see LANGUAGE-GAPS.md).
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
BINARY = Path(os.environ.get("SOCIAL_CORE_BIN", HERE / ("social_core.exe" if os.name == "nt" else "social_core")))


def request(addr: str, path: str, body: dict | None = None):
    data = None if body is None else json.dumps(body).encode("utf-8")
    req = urllib.request.Request(
        f"http://{addr}{path}",
        method="POST" if body is not None else "GET",
        data=data,
        headers={"Content-Type": "application/json"} if data is not None else {},
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        return err.code, json.loads(err.read().decode("utf-8"))


def effect_names(body: dict) -> list[str]:
    names = []
    for effect in body.get("effects") or []:
        if isinstance(effect, dict) and len(effect) == 1:
            names.append(next(iter(effect)))
    return names


def main() -> int:
    if not BINARY.exists():
        print(f"FAIL: binary not found: {BINARY}; compile core.ax first", flush=True)
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        env = os.environ.copy()
        env["AXIOM_SERVICE_DATA"] = str(Path(tmp) / "state.json")
        env["AXIOM_SERVICE_ADDR"] = "127.0.0.1:0"
        env["AXIOM_EFFECT_SINK"] = str(Path(tmp) / "effects.jsonl")
        proc = subprocess.Popen(
            [str(BINARY), "api"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=env,
        )
        try:
            line = proc.stdout.readline().strip()
            if not line.startswith("listening "):
                print(f"FAIL: service did not start: {line!r} {proc.stderr.read()}", flush=True)
                return 1
            addr = line.split(" ", 1)[1]
            step = 0

            def invoke(key: str, event: dict):
                nonlocal step
                step += 1
                code, body = request(
                    addr,
                    "/invoke",
                    {"key": key, "op_id": f"op-{step}", "event": event},
                )
                if code != 200:
                    raise RuntimeError(f"invoke failed ({code}): {body}")
                return body

            # Happy path: application -> 106 -> request module -> agreement -> 19 -> signed -> 206 -> deposit opened -> 3 -> details -> response.
            key = "1000000001"
            body = invoke(key, {"Open": ["client-1", "11223344595", "1985-04-12", True, True, 0]})
            assert effect_names(body) == ["Queue"], body
            assert body["effects"][0]["Queue"][0] == "SEND_ACCEPTANCE_STATUS"
            body = invoke(key, {"OutboxSent": ["SEND_ACCEPTANCE_STATUS"]})
            assert effect_names(body) == []
            body = invoke(key, {"Ticket": ["106", "client-1", "ACCEPTED", ""]})
            assert effect_names(body) == ["Close", "Queue"], body
            assert body["effects"][1]["Queue"][0] == "SEND_APPLICATION_TO_REQUEST_MODULE"
            body = invoke(key, {"OutboxSent": ["SEND_APPLICATION_TO_REQUEST_MODULE"]})
            assert effect_names(body) == []
            body = invoke(key, {"Agreement": ["client-1", "social-deposit/1/bank.pdf", "social-deposit/1/bank.pdf.sig", "2026-10-22T18:30:00+03:00"]})
            assert effect_names(body) == ["Queue"], body
            body = invoke(key, {"OutboxSent": ["SEND_AGREEMENT_TO_EPGU"]})
            assert effect_names(body) == []
            body = invoke(key, {"Ticket": ["19", "client-1", "ACCEPTED", ""]})
            assert effect_names(body) == ["Close"], body
            body = invoke(key, {"Signed": ["signed-1", "ACCEPTED", "GOSKEY_UKEP", "2026-10-22T18:30:00+03:00"]})
            assert effect_names(body) == ["Queue"], body
            assert body["effects"][0]["Queue"][0] == "SEND_SIGNED_AGREEMENT_RECEIPT_TO_EPGU"
            body = invoke(key, {"OutboxSent": ["SEND_SIGNED_AGREEMENT_RECEIPT_TO_EPGU"]})
            assert effect_names(body) == []
            body = invoke(key, {"Ticket": ["206", "signed-1", "ACCEPTED", ""]})
            assert effect_names(body) == ["Close", "Queue"], body
            assert body["effects"][1]["Queue"][0] == "SEND_SIGNED_AGREEMENT_TO_REQUEST_MODULE"
            body = invoke(key, {"OutboxSent": ["SEND_SIGNED_AGREEMENT_TO_REQUEST_MODULE"]})
            assert effect_names(body) == []
            body = invoke(key, {"DepositOpened": ["40817810099910004312", "2026-11-01", "2027-11-01", "12345678900", "1990-01-02"]})
            assert effect_names(body) == ["Queue"], body
            assert body["effects"][0]["Queue"][0] == "SEND_SERVICE_PROVIDED_TO_EPGU"
            body = invoke(key, {"OutboxSent": ["SEND_SERVICE_PROVIDED_TO_EPGU"]})
            assert effect_names(body) == []
            body = invoke(key, {"Ticket": ["3", "signed-1", "ACCEPTED", ""]})
            assert effect_names(body) == ["Close", "Queue"], body
            assert body["effects"][1]["Queue"][0] == "SEND_ACCOUNT_DETAILS_TO_EPGU"
            body = invoke(key, {"OutboxSent": ["SEND_ACCOUNT_DETAILS_TO_EPGU"]})
            assert effect_names(body) == []
            body = invoke(key, {"AccountInfoResponse": ["signed-1", "SUCCESS"]})
            assert effect_names(body) == ["Close"], body
            _, state = request(addr, f"/state/{key}")
            assert state["state"]["status"] == 24, state

            # Account branch: application kind=1, refusal of signing.
            key2 = "1000000002"
            invoke(key2, {"Open": ["client-2", "11223344595", "1985-04-12", True, True, 1]})
            invoke(key2, {"OutboxSent": ["SEND_ACCEPTANCE_STATUS"]})
            invoke(key2, {"Ticket": ["106", "client-2", "ACCEPTED", ""]})
            invoke(key2, {"OutboxSent": ["SEND_APPLICATION_TO_REQUEST_MODULE"]})
            invoke(key2, {"Agreement": ["client-2", "k", "s", "d"]})
            invoke(key2, {"OutboxSent": ["SEND_AGREEMENT_TO_EPGU"]})
            body = invoke(key2, {"SigningRefusal": ["refusal-2", "ERROR", "no"]})
            assert effect_names(body) == ["Queue"], body
            assert body["effects"][0]["Queue"][0] == "SEND_SIGNING_REFUSAL_RECEIPT_TO_EPGU"
            body = invoke(key2, {"Signed": ["signed-2", "ACCEPTED", "PEP_SMS", "d"]})
            assert effect_names(body) == ["DeadLetter"], body

            # Business refusal after signed agreement, plus ticket 4.
            key3 = "1000000003"
            invoke(key3, {"Open": ["client-3", "11223344595", "1985-04-12", True, True, 0]})
            invoke(key3, {"OutboxSent": ["SEND_ACCEPTANCE_STATUS"]})
            invoke(key3, {"Ticket": ["106", "client-3", "ACCEPTED", ""]})
            invoke(key3, {"OutboxSent": ["SEND_APPLICATION_TO_REQUEST_MODULE"]})
            body = invoke(key3, {"RequestModuleRefusal": ["timeout"]})
            assert effect_names(body) == ["Queue"], body
            assert body["effects"][0]["Queue"][0] == "SEND_REJECTION_TO_EPGU"
            invoke(key3, {"OutboxSent": ["SEND_REJECTION_TO_EPGU"]})
            body = invoke(key3, {"Ticket": ["4", "client-3", "ACCEPTED", ""]})
            assert effect_names(body) == ["Close"], body

            # Invalid application lands in dead letter (data validation path).
            body = invoke("1000000004", {"Open": ["", "11223344595", "1985-04-12", True, True, 0]})
            assert effect_names(body) == ["DeadLetter"], body

            # Separate deposit-closed command (no application aggregate).
            body = invoke("msg-1", {"DepositClosed": ["msg-1", "msg-1", "msg-1", "12345678900", "1990-01-01", "40817810099910004312", "2026-11-01"]})
            assert effect_names(body) == ["Queue"], body
            assert body["effects"][0]["Queue"][0] == "SEND_DEPOSIT_ACCOUNT_INFO_TO_EPGU"

            print("SOCIAL CORE SMOKE PASSED", flush=True)
            return 0
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()


if __name__ == "__main__":
    sys.exit(main())
