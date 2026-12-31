"""Tests for the published explorer's run service, scripts/explorer_service.py.
Run: python -m unittest discover -s scripts -p 'test_explorer*.py'"""

import json
import os
import stat
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer
from pathlib import Path

import explorer_service as svc
from explorer import Refused
from test_explorer_sandbox import needs_sandbox

HERE = Path(__file__).resolve().parent
FAKE_MOJO = str(HERE / "fake_mojo.py")
ORIGIN = "https://p.ocmatos.com"


class TheBudget(unittest.TestCase):
    def test_per_client(self):
        budget = svc.Budget(per_client=3, window=60, per_day=100)
        budget.take("a", 1, now=0)
        budget.take("a", 2, now=1)
        with self.assertRaises(Refused) as e:
            budget.take("a", 1, now=2)
        self.assertEqual(e.exception.status, 429)
        budget.take("b", 3, now=2)
        budget.take("a", 1, now=61)

    def test_per_day(self):
        budget = svc.Budget(per_client=100, window=60, per_day=5)
        budget.take("a", 5, now=10)
        with self.assertRaises(Refused):
            budget.take("b", 1, now=20)
        budget.take("b", 1, now=86400 + 1)

    def test_a_refused_run_costs_nothing(self):
        budget = svc.Budget(per_client=2, window=60, per_day=2)
        with self.assertRaises(Refused):
            budget.take("a", 5, now=0)
        budget.take("a", 2, now=0)

    def test_the_client_is_the_address_the_front_end_saw(self):
        self.assertEqual(
            svc.client_of({"X-Forwarded-For": "1.1.1.1, 2.2.2.2"}), "2.2.2.2"
        )
        self.assertEqual(svc.client_of({}), "unknown")


class TheServer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        model = Path(cls.tmp.name) / "model"
        model.write_text("#!/bin/sh\necho hi\n")
        model.chmod(model.stat().st_mode | stat.S_IXUSR)
        service = svc.Service(FAKE_MOJO, model, 1)
        budget = svc.Budget(per_client=4, window=600, per_day=100)
        cls.server = ThreadingHTTPServer(
            ("127.0.0.1", 0), svc.handler_for(service, budget)
        )
        cls.server.daemon_threads = True
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()
        cls.tmp.cleanup()

    def call(self, path, body=None, origin=ORIGIN, method=None, client="9.9.9.9"):
        headers = {"X-Forwarded-For": client}
        if origin:
            headers["Origin"] = origin
        data = None
        if body is not None:
            data = body if isinstance(body, bytes) else json.dumps(body).encode()
            headers["Content-Type"] = "application/json"
        req = urllib.request.Request(self.base + path, data, headers, method=method)
        try:
            with urllib.request.urlopen(req, timeout=60) as res:
                return res.status, dict(res.headers), res.read()
        except urllib.error.HTTPError as e:
            return e.code, dict(e.headers), e.read()

    @needs_sandbox
    def test_a_run(self):
        source = "# PRINT hi\n"
        status, headers, data = self.call(
            "/api/run", {"source": source, "level": "default"}
        )
        self.assertEqual(status, 200, data)
        self.assertEqual(headers["Access-Control-Allow-Origin"], ORIGIN)
        answer = json.loads(data)
        self.assertEqual(answer["compiler"]["result"]["stdout"], ["hi"])
        self.assertEqual(answer["model"]["result"]["stdout"], ["hi"])
        self.assertEqual(answer["verdict"]["state"], "agree")

    def test_another_origin_is_refused(self):
        for origin in ("https://evil.example", None):
            with self.subTest(origin=origin):
                status, headers, _ = self.call(
                    "/api/run", {"source": ""}, origin=origin
                )
                self.assertEqual(status, 403)
                self.assertNotIn("Access-Control-Allow-Origin", headers)

    def test_the_preflight(self):
        status, headers, _ = self.call("/api/run", origin=ORIGIN, method="OPTIONS")
        self.assertEqual(status, 204)
        self.assertEqual(headers["Access-Control-Allow-Origin"], ORIGIN)
        self.assertIn("Content-Type", headers["Access-Control-Allow-Headers"])
        status, _, _ = self.call(
            "/api/run", origin="https://evil.example", method="OPTIONS"
        )
        self.assertEqual(status, 403)

    def test_bad_requests(self):
        cases = [
            ("/api/run", b"not json", 400),
            ("/api/run", {"source": "x" * (svc.MAX_SOURCE + 1)}, 400),
            ("/api/run", b"{" + b" " * svc.MAX_BODY + b"}", 413),
            ("/api/run", {"source": "", "level": "-O9"}, 400),
            ("/api/spec", {}, 404),
        ]
        for path, body, expected in cases:
            with self.subTest(path=path, expected=expected):
                status, _, _ = self.call(path, body, client="8.8.8.8")
                self.assertEqual(status, expected)

    def test_too_many_runs(self):
        body = {"source": "# PRINT x\n", "level": "default"}
        statuses = [self.call("/api/run", body, client="7.7.7.7")[0] for _ in range(5)]
        self.assertEqual(statuses, [200, 200, 200, 200, 429])

    def test_health(self):
        status, _, data = self.call("/health", origin=None)
        self.assertEqual(status, 200)
        self.assertIn("compiler", json.loads(data))


if __name__ == "__main__":
    os.chdir(HERE)
    unittest.main()
