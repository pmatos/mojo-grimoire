#!/usr/bin/env python3
"""The public service that runs a visitor's program for the published
explorer (docs/decisions/conformance-explorer.md#the-run-service).

Usage:
  scripts/explorer_service.py [--mojo WRAPPER] [--model EXE] [--port N]
                              [--origin ORIGIN]...
      Serves POST /api/run and POST /api/sweep, as the local explorer does,
      and GET /health, on 0.0.0.0:N ($PORT, else 8080). The compiler is
      the wrapper from --mojo or $MOJO, and the model --model, by default
      lean/.lake/build/bin/mojo-grimoire.

It runs arbitrary code from anyone, so it runs only inside a sandbox: the
container of deploy/explorer/, on Cloud Run, whose runtime is gVisor, with
no route out to the internet and a service account with no roles. On top of
that each run gets the local explorer's own guards, a sandbox, a fresh temporary
directory, tighter limits, and a reaper for every process it starts; and
the service answers only the explorer's own page, by Origin, one run at a
time, within a run budget per client and per day.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import threading
import time
from collections import defaultdict, deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import explorer_proc
import explorer_reap
import explorer_run as run
import explorer_sandbox
from conformance import MODEL, load_patterns
from explorer import Explorer, Refused, compiler_version
from explorer_suite import Suite

ORIGINS = ("https://p.ocmatos.com",)
MAX_BODY = 32 * 1024
MAX_SOURCE = 16 * 1024
# A build takes about 3.5 s and a model run about 13 ms; a sweep is five
# builds and costs five runs.
LIMITS = run.Limits(
    build=60.0,
    run=10.0,
    model=10.0,
    output=64 * 1024,
    memory=4 << 30,
    fsize=64 << 20,
    tasks=256,
)
COST = {"/api/run": 1, "/api/sweep": len(run.SWEEP_LEVELS)}


class Budget:
    """How many runs each client may start in a window, and all clients in
    a day, so that the service stays within its free tier."""

    def __init__(self, per_client: int, window: float, per_day: int) -> None:
        self.per_client, self.window, self.per_day = per_client, window, per_day
        self.lock = threading.Lock()
        self.clients: dict[str, deque] = defaultdict(deque)
        self.day = (0, 0)

    def take(self, client: str, cost: int, now: float | None = None) -> None:
        now = time.time() if now is None else now
        with self.lock:
            today = int(now // 86400)
            day, used = self.day if self.day[0] == today else (today, 0)
            if used + cost > self.per_day:
                raise Refused(429, "the explorer has used its runs for today")
            stamps = self.clients[client]
            while stamps and stamps[0] <= now - self.window:
                stamps.popleft()
            if len(stamps) + cost > self.per_client:
                raise Refused(429, "too many runs; wait a few minutes")
            stamps.extend([now] * cost)
            self.day = (day, used + cost)
            # Forget clients with nothing in their window.
            for key in [k for k, v in self.clients.items() if not v]:
                del self.clients[key]


class Service(Explorer):
    """The local explorer's runs, its verdicts and its suite, without its
    session, spec or page."""

    def __init__(self, mojo: str, model, jobs: int) -> None:
        self.mojo = mojo
        self.model = model
        self.jobs = jobs
        self.limits = LIMITS
        # Cloud Run sends one request at a time, but does not stop one that
        # it gave up on, so one more may wait for that to end.
        explorer_proc.configure(jobs, jobs)
        self.patterns = load_patterns()
        self.suite = Suite()
        self.version = compiler_version(mojo)

    def source_of(self, body: dict) -> str:
        source = super().source_of(body)
        if len(source.encode()) > MAX_SOURCE:
            raise Refused(400, f"source must be at most {MAX_SOURCE} bytes")
        return source


def client_of(headers) -> str:
    """The visitor's address: Cloud Run's front end appends it to
    X-Forwarded-For, so the last entry is the one it saw."""
    forwarded = headers.get("X-Forwarded-For") or ""
    return forwarded.split(",")[-1].strip() or "unknown"


def handler_for(service: Service, budget: Budget, origins=ORIGINS):
    class Handler(BaseHTTPRequestHandler):
        server_version = "mojo-explorer-service"
        sys_version = ""
        timeout = 30

        def log_message(self, format, *args):
            sys.stderr.write(
                f"{self.command} {self.path.split('?')[0]}: {args[1] if len(args) > 1 else ''}\n"
            )

        def cors(self) -> None:
            origin = self.headers.get("Origin")
            if origin in origins:
                self.send_header("Access-Control-Allow-Origin", origin)
                self.send_header("Vary", "Origin")

        def send_json(self, status: int, data) -> None:
            body = json.dumps(data).encode()
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Cache-Control", "no-store")
            self.cors()
            self.end_headers()
            self.wfile.write(body)

        def do_OPTIONS(self):
            if self.headers.get("Origin") not in origins:
                return self.send_json(403, {"error": "wrong Origin"})
            self.send_response(204)
            self.cors()
            self.send_header("Access-Control-Allow-Methods", "POST")
            self.send_header("Access-Control-Allow-Headers", "Content-Type")
            self.send_header("Access-Control-Max-Age", "600")
            self.send_header("Content-Length", "0")
            self.end_headers()

        def do_GET(self):
            if self.path == "/health":
                return self.send_json(200, {"compiler": service.version})
            self.send_json(404, {"error": "not found"})

        def do_POST(self):
            try:
                if self.headers.get("Origin") not in origins:
                    raise Refused(403, "wrong Origin")
                path = self.path.split("?")[0]
                if path not in COST:
                    raise Refused(404, "no such API")
                body = self.read_body()
                budget.take(client_of(self.headers), COST[path])
                answer = service.post_api(path, body)
                self.send_json(200, answer)
            except explorer_proc.Busy:
                self.send_json(503, {"error": "the explorer is busy; try again"})
            except Refused as e:
                self.send_json(e.status, {"error": str(e)})
            except Exception as e:
                self.send_json(500, {"error": type(e).__name__})
                raise

        def read_body(self) -> dict:
            kind = (self.headers.get("Content-Type") or "").split(";")[0].strip()
            if kind != "application/json":
                raise Refused(415, "the body must be application/json")
            given = (self.headers.get("Content-Length") or "").strip()
            if not given.isdigit() or len(given) > 9:
                raise Refused(400, "the body needs a valid Content-Length")
            length = int(given)
            if not 0 < length <= MAX_BODY:
                raise Refused(413, f"the body must be at most {MAX_BODY} bytes")
            try:
                body = json.loads(self.rfile.read(length))
            except ValueError as e:
                raise Refused(400, "the body is not JSON") from e
            if not isinstance(body, dict):
                raise Refused(400, "the body must be an object")
            return body

    return Handler


def main(argv: list[str]) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--mojo", default=os.environ.get("MOJO"))
    p.add_argument("--model", default=str(MODEL))
    p.add_argument("--port", type=int, default=int(os.environ.get("PORT", "8080")))
    p.add_argument(
        "--per-client", type=int, default=20, help="runs per client in 10 minutes"
    )
    p.add_argument(
        "--per-day", type=int, default=1000, help="runs of all clients in a day"
    )
    p.add_argument(
        "--origin", action="append", help=f"the page's origin (default: {ORIGINS[0]})"
    )
    args = p.parse_args(argv)
    if not args.mojo:
        p.error("give the compiler wrapper with --mojo WRAPPER or $MOJO")
    if why := explorer_sandbox.problem():
        print(f"error: {why}", file=sys.stderr)
        return 1
    service = Service(args.mojo, Path(args.model), 1)
    budget = Budget(args.per_client, 600.0, args.per_day)
    server = ThreadingHTTPServer(
        ("0.0.0.0", args.port),
        handler_for(service, budget, tuple(args.origin or ORIGINS)),
    )
    server.daemon_threads = True
    if not explorer_reap.become_subreaper():
        print("warning: cannot become a subreaper", file=sys.stderr)
    explorer_reap.start_reaper()
    print(f"serving {service.version} on port {args.port}", flush=True)
    try:
        server.serve_forever()
    finally:
        server.server_close()
        explorer_reap.reap_orphans()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
