"""Tests of scripts/conformance_nightly.py, the weekly run of the suite on
the newest nightly (#1503). They build with scripts/fake_mojo.py."""

import io
import json
import re
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import conformance_nightly as nightly
from conformance_compiler import Result

HERE = Path(__file__).resolve().parent
VERSION = "Mojo 9.9.9.dev1 (abc123)"


def quietly(fn, *args):
    out = io.StringIO()
    with redirect_stdout(out), redirect_stderr(io.StringIO()):
        code = fn(*args)
    return code, out.getvalue()


class Compare(unittest.TestCase):
    OLD = Result("finished", ("1",))

    def test_the_same_result_is_no_change(self):
        self.assertIsNone(nightly.compare("p", self.OLD, self.OLD, self.OLD))

    def test_a_new_message_of_the_same_class_is_no_change(self):
        old = Result("rejected", (), "typeMismatch", "old words")
        new = Result("rejected", (), "typeMismatch", "new words")
        self.assertIsNone(nightly.compare("p", old, new, new))

    def test_kinds(self):
        other = Result("finished", ("2",))
        error = Result("error", (), None, "timed out: mojo")
        self.assertEqual(
            nightly.compare("p", self.OLD, other, other)["kind"], "result changed"
        )
        self.assertEqual(
            nightly.compare("p", self.OLD, self.OLD, other)["kind"], "levels differ"
        )
        self.assertEqual(
            nightly.compare("p", self.OLD, self.OLD, error)["kind"], "no result"
        )
        self.assertEqual(
            nightly.compare("p", None, self.OLD, self.OLD)["kind"], "unrecorded"
        )

    def test_a_new_class_is_a_change(self):
        old = Result("rejected", (), "typeMismatch", "m")
        new = Result("rejected", (), "invalidType", "m")
        self.assertEqual(nightly.compare("p", old, new, new)["kind"], "result changed")

    def test_shares_cover_every_program_once(self):
        items = list(range(23))
        shares = [nightly.share(items, i, 4) for i in range(4)]
        self.assertEqual(sorted(x for s in shares for x in s), items)

    def test_failed_runs_agree_when_one_output_starts_the_other(self):
        short = Result("failed", ("a", "b"))
        self.assertTrue(nightly.same_run(short, Result("failed", ("a", "b", "c"))))
        self.assertFalse(nightly.same_run(short, Result("failed", ("a", "x", "c"))))
        self.assertFalse(
            nightly.same_run(Result("finished", ("a",)), Result("finished", ("a", "b")))
        )


class Run(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.mojo = self.root / "mojo"
        self.mojo.write_text(
            f'#!/bin/sh\n[ "$1" = --version ] && echo "{VERSION}" && exit 0\n'
            f'exec python3 "{HERE / "fake_mojo.py"}" "$@"\n'
        )
        self.mojo.chmod(0o755)

    def tearDown(self):
        self.tmp.cleanup()

    def program(self, name, text, recorded=None):
        path = self.root / f"{name}.mojo"
        path.write_text(text)
        if recorded is not None:
            path.with_suffix(".json").write_text(json.dumps(recorded))
        return path

    def run_share(self, programs, bugs, shard="0/1"):
        out = self.root / "share.json"
        args = [
            "--mojo",
            str(self.mojo),
            "--pin",
            str(self.mojo),
            "--shard",
            shard,
            "--out",
            str(out),
        ]
        with (
            mock.patch.object(nightly, "programs", return_value=programs),
            mock.patch.object(nightly, "bug_entries", return_value=bugs),
            mock.patch.object(nightly, "name_of", side_effect=lambda p: p.stem),
        ):
            code, _ = quietly(nightly.run, args)
        return code, json.loads(out.read_text()) if out.exists() else None

    def test_lists_only_the_programs_that_changed(self):
        same = self.program(
            "same",
            "# PRINT a\n",
            {"outcome": "finished", "stdout": ["a"], "class": None},
        )
        moved = self.program(
            "moved",
            "# PRINT b\n",
            {"outcome": "finished", "stdout": ["a"], "class": None},
        )
        levels = self.program("levels", "# PRINT a\n# LEVEL -O0 x\n", None)
        code, data = self.run_share([same, moved, levels], [("D-0001", "# PRINT a\n")])
        self.assertEqual(code, 0)
        self.assertEqual(data["version"], VERSION)
        self.assertEqual(
            {e["name"]: e["kind"] for e in data["changed"]},
            {"moved": "result changed", "levels": "levels differ"},
        )
        self.assertEqual(data["bugs"], [])

    def test_only_the_first_share_runs_the_bugs(self):
        prog = self.program(
            "p", "# PRINT a\n", {"outcome": "finished", "stdout": ["a"], "class": None}
        )
        with mock.patch.object(nightly, "run_bug") as run_bug:
            self.run_share([prog], [("D-0001", "# PRINT a\n")], shard="1/2")
        run_bug.assert_not_called()

    def test_refuses_a_bad_shard(self):
        code, data = self.run_share([], [], shard="2/2")
        self.assertEqual(code, 2)
        self.assertIsNone(data)


def entry(name="p", kind="result changed", **fields):
    base = {
        "name": name,
        "kind": kind,
        "detail": None,
        "pin": {
            "outcome": "finished",
            "stdout": ["1"],
            "class": None,
            "diagnostic": None,
        },
        "new": {
            "outcome": "finished",
            "stdout": ["2"],
            "class": None,
            "diagnostic": None,
        },
    }
    return base | fields


class Bugs(unittest.TestCase):
    def check(self, pin_runs, new):
        runs = iter(pin_runs)

        def build(_program, mojo, _patterns, _flags):
            return new if mojo == "new" else next(runs)

        with (
            tempfile.TemporaryDirectory() as tmp,
            mock.patch.object(nightly, "build_at", build),
        ):
            return nightly.run_bug("D-1", "src", "new", "pin", [], Path(tmp))

    def test_a_stable_reproducer_reports_a_new_output(self):
        one, two = Result("finished", ("1",)), Result("finished", ("2",))
        self.assertEqual(self.check([one, one], two)["kind"], "bug")

    def test_an_unstable_reproducer_reports_only_a_new_outcome(self):
        one, two, three = (Result("finished", (x,)) for x in "123")
        self.assertIsNone(self.check([one, two], three))
        rejected = Result("rejected", (), "typeMismatch", "m")
        self.assertEqual(self.check([one, two], rejected)["kind"], "bug")


class Report(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def share(self, name, data):
        path = self.root / f"{name}.json"
        path.write_text(json.dumps(data))
        return str(path)

    def report(self, files, shards=1, link=None):
        out = self.root / "report.md"
        args = ["--shards", str(shards), "--out", str(out), *files]
        args += ["--link", link] if link else []
        code, _ = quietly(nightly.report, args)
        return code, out.read_text() if code == 0 else None

    def data(self, changed=(), bugs=(), version=VERSION):
        return {
            "version": version,
            "shard": "0/1",
            "programs": 3,
            "changed": list(changed),
            "bugs": list(bugs),
        }

    def test_counts_and_version(self):
        code, text = self.report([self.share("a", self.data([entry()]))])
        self.assertEqual(code, 0)
        self.assertIn(f"## The suite on `{VERSION}`", text)
        self.assertIn("| result changed | 1 |", text)

    def test_says_when_shares_are_missing(self):
        code, text = self.report([self.share("a", self.data())], shards=4)
        self.assertEqual(code, 0)
        self.assertIn("1 of 4 shares reported", text)
        code, text = self.report([], shards=4)
        self.assertIn("0 of 4 shares reported", text)

    def test_compiler_text_stays_in_a_code_block(self):
        hostile = "~~~~~~\n```\n@someone </details> <script>"
        bad = entry(
            name="x``y",
            new={
                "outcome": "rejected",
                "stdout": [hostile],
                "class": "c",
                "diagnostic": hostile,
            },
        )
        code, text = self.report(
            [self.share("a", self.data([bad], version="Mojo `x` @someone"))]
        )
        self.assertEqual(code, 0)
        # A fence opens on a line of three or more tildes, and only a line of
        # as many tildes or more closes it; both may be indented 3 spaces.
        outside, opened = [], 0
        for line in str(text).splitlines():
            tildes = re.fullmatch(r" {0,3}(~{3,})\s*", line)
            if not opened and tildes:
                opened = len(tildes[1])
            elif opened and tildes and len(tildes[1]) >= opened:
                opened = 0
            elif not opened:
                outside.append(line)
        self.assertEqual(opened, 0)
        self.assertNotIn("@someone", "\n".join(outside))
        self.assertNotIn("<script>", "\n".join(outside))

    def test_fits_in_one_comment(self):
        big = [
            entry(
                name=f"p{i}",
                pin={
                    "outcome": "finished",
                    "stdout": ["x" * 400] * 30,
                    "class": None,
                    "diagnostic": None,
                },
            )
            for i in range(3000)
        ]
        code, text = self.report(
            [self.share("a", self.data(big))],
            link="https://github.com/o/r/actions/runs/1",
        )
        self.assertEqual(code, 0)
        self.assertLess(len(text), 65_536)
        self.assertIn("more are not shown", text)
        self.assertTrue(
            text.rstrip().endswith("(https://github.com/o/r/actions/runs/1)")
        )

    def test_an_unsound_share_counts_as_missing(self):
        good = self.share("good", self.data())
        unsound = [
            self.data([{"kind": "made up"}]),
            self.data() | {"programs": True},
            self.data() | {"programs": 10**12},
            self.data() | {"changed": {"a": 1}},
            "not an object",
        ]
        files = [self.share(f"bad{i}", d) for i, d in enumerate(unsound)]
        (self.root / "broken.json").write_text("{")
        code, text = self.report(
            [good, *files, str(self.root / "broken.json")], shards=7
        )
        self.assertEqual(code, 0)
        self.assertIn("1 of 7 shares reported", str(text))

    def test_refuses_a_link_that_is_not_a_run(self):
        code, _ = self.report(
            [self.share("a", self.data())], link="https://example.com/x"
        )
        self.assertEqual(code, 2)

    def test_a_ruled_level_difference_is_no_change(self):
        one, other = Result("finished", ("1",)), Result("finished", ("2",))
        self.assertIsNone(nightly.compare("p", one, one, other, ruled=True))


if __name__ == "__main__":
    unittest.main()
