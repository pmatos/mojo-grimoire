"""Tests for scripts/conformance_rejections.py."""

import io
import json
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import conformance
import conformance_rejections as rejections

HERE = Path(__file__).parent
PAGE = "conformance-parse-x.md"
TABLE = "| Program | Error | Guard |\n|---|---|---|\n| `a` | bad | g |\n"


class Files(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "p.template").write_text("#each\n$body\n#end\n")
        self.file = self.root / "x.cases.json"

    def write(self, *cases, rows=None):
        rows = {"r01": "`a`"} if rows is None else rows
        data = {"template": "p.template", "page": PAGE, "rows": rows}
        self.file.write_text(json.dumps(data | {"cases": list(cases)}))

    def case(self, text, name="x_r01_0", **result):
        return {"name": name, "statements": [text], **result}

    def stored(self):
        return json.loads(self.file.read_text())["cases"]

    def run_quietly(self, command, *args):
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            return command(*args), out.getvalue()

    def script(self, name, body):
        path = self.root / name
        path.write_text("#!/bin/sh\n" + body)
        path.chmod(0o755)
        return path


class Record(Files):
    def record(self):
        mojo = self.script("mojo", f'exec python3 "{HERE / "fake_mojo.py"}" "$@"\n')
        return self.run_quietly(rejections.record, str(mojo), 1, [self.file])

    def test_stores_the_first_error_and_lists_the_change(self):
        self.write(self.case("# REJECT"))
        code, out = self.record()
        self.assertEqual(code, 0)
        self.assertEqual(self.stored()[0]["line"], 1)
        self.assertEqual(
            self.stored()[0]["diagnostic"], "use of uninitialized value 'a'"
        )
        self.assertIn("x_r01_0: no result -> line 1: use of", out)
        self.assertIn("0 changed", self.record()[1])

    def test_an_accepted_program_loses_its_old_error(self):
        self.write(self.case("# fine", line=3, diagnostic="old", excused="D-0001"))
        code, out = self.record()
        self.assertEqual(code, 0)
        self.assertIn("line 3: old -> accepted", out)
        self.assertEqual(
            self.stored(), [self.case("# fine", excused="D-0001", accepted=True)]
        )

    def test_a_crash_is_not_recorded(self):
        self.write(self.case("# CRASH -o", line=3, diagnostic="old"))
        code, out = self.record()
        self.assertEqual(code, 1)
        self.assertIn("x_r01_0: the build hangs, or fails", out)
        self.assertEqual(self.stored()[0]["diagnostic"], "old")

    def test_a_template_that_drops_the_program_is_refused(self):
        self.write(self.case("# REJECT"))
        (self.root / "p.template").write_text("$body\n")
        with self.assertRaisesRegex(ValueError, "drops a statement"):
            rejections.load([self.file])

    def test_a_hang_is_not_recorded_and_the_others_are(self):
        self.write(self.case("# REJECT"), self.case("# hangs", "x_r01_1"))
        real = rejections.run

        def run(command, program, timeout=0):
            if "hangs" in program:
                raise subprocess.TimeoutExpired(command, timeout)
            return real(command, program, 60)

        with mock.patch.object(rejections, "run", run):
            code, out = self.record()
        self.assertEqual(code, 1)
        self.assertIn("x_r01_0: no result -> line 1", out)
        self.assertIn("x_r01_1: the build hangs", out)
        self.assertIn("line", self.stored()[0])

    def test_the_suites_record_refuses_these_files(self):
        with self.assertRaisesRegex(ValueError, "conformance_rejections.py records"):
            conformance.jobs_and_programs(
                [str(rejections.PROGRAMS / "list.cases.json")], 1
            )

    def test_malformed_files_are_refused(self):
        self.write(self.case("a"), self.case("b"))
        with self.assertRaisesRegex(ValueError, "x_r01_0 is also in"):
            rejections.load([self.file])
        self.file.write_text('{"template": "p.template", "cases": [], "more": 1}')
        with self.assertRaisesRegex(ValueError, "fields .'more', 'page', 'rows'"):
            rejections.load([self.file])

    def test_no_files_and_bad_arguments_fail(self):
        with mock.patch.object(rejections, "PROGRAMS", self.root / "none"):
            code, out = self.run_quietly(rejections.main, ["check"])
        self.assertEqual(code, 2)
        self.assertIn("no program in", out)
        self.assertEqual(self.run_quietly(rejections.main, ["record"])[0], 2)
        gone = str(self.root / "gone")
        self.assertEqual(
            self.run_quietly(rejections.main, ["check", "--model", gone])[0], 2
        )


class Check(Files):
    def check(self, *, says="syntax error: line 2: bad", page=TABLE, code=3):
        model = self.script("model", f'echo "{says}" >&2\nexit {code}\n')
        (self.root / PAGE).write_text(page)
        (self.root / "log.md").write_text("## D-0001: a bug\n\n### D-0001\n")
        with (
            mock.patch.object(rejections, "PAGES", self.root),
            mock.patch.object(rejections, "is_entry", lambda e, _log: e == "D-0001"),
        ):
            return self.run_quietly(rejections.check, model, [self.file])

    def test_the_same_line_agrees(self):
        self.write(self.case("x", line=2, diagnostic="bad"))
        self.assertEqual(self.check()[0], 0)

    def test_an_error_may_name_its_file(self):
        self.write(self.case("x", line=2, diagnostic="bad"))
        self.assertEqual(self.check(says="syntax error: program.mojo:2: bad")[0], 0)
        self.assertEqual(self.check(says="syntax error: program.mojo:3: bad")[0], 1)

    def test_another_line_or_no_syntax_error_disagrees(self):
        self.write(self.case("x", line=1, diagnostic="bad"))
        code, out = self.check()
        self.assertEqual(code, 1)
        self.assertIn("gives line 1: bad, the model a syntax error on line 2", out)
        self.assertIn(
            "the model exit code 3", self.check(says="rejected: duplicate")[1]
        )

    def test_an_accepted_program_must_be_read(self):
        self.write(self.case("x", accepted=True))
        self.assertEqual(self.check()[0], 1)
        self.assertEqual(self.check(says="", code=0)[0], 0)
        self.assertIn("the model exit code 1", self.check(says="", code=1)[1])

    def test_a_program_needs_a_result(self):
        self.write(self.case("x"))
        self.assertIn("no recorded result", self.check()[1])

    def test_a_ruling_excuses_only_a_disagreement(self):
        self.write(self.case("x", accepted=True, excused="D-0001"))
        self.assertEqual(self.check()[0], 0)
        self.assertIn("excuses it no more", self.check(says="", code=0)[1])
        self.assertIn("the model exit code 139", self.check(says="", code=139)[1])
        self.write(self.case("x", accepted=True, excused="D-9999"))
        self.assertIn("D-9999 is neither an issue nor", self.check()[1])
        self.write(self.case("x", accepted=True, excused="#12"))
        self.assertEqual(self.check()[0], 0)
        self.write(self.case("x", excused="#12"))
        self.assertIn("no recorded result", self.check()[1])

    def test_rows_and_programs_must_match(self):
        self.write(self.case("x", line=2, diagnostic="bad"))
        more = TABLE + "| `b \\| c` | bad | g |\n"
        self.assertIn("no program for `b \\| c`", self.check(page=more)[1])
        self.assertIn("no row `a`", self.check(page="")[1])
        rows = {"r01": "`a`", "r02": "`z`"}
        self.write(self.case("x", line=2, diagnostic="bad"), rows=rows)
        self.assertIn("r02 has no program", self.check()[1])
        self.write(self.case("x", "x_r07_0", line=2, diagnostic="bad"))
        self.assertIn("x_r07_0: its file has no row", self.check()[1])


class SeveralFiles(Check):
    """Cases that hold the texts of a program's files."""

    def write(self, *cases, rows=None):
        rows = {"r01": "`a`"} if rows is None else rows
        data = {"page": PAGE, "rows": rows, "cases": list(cases)}
        self.file.write_text(json.dumps(data))

    def case(self, text, name="x_r01_0", **result):
        return {"name": name, "files": {"main.mojo": "", "p/a.mojo": text}, **result}

    def test_the_result_names_the_file(self):
        mojo = self.script(
            "mojo",
            'd=$(dirname "$2"); grep -q bad "$d/p/a.mojo" || exit 0\n'
            'echo "$d/p/a.mojo:4:1: error: bad" >&2; exit 1\n',
        )
        self.write(self.case("bad"), self.case("fine", "x_r01_1"))
        code, out = self.run_quietly(rejections.record, str(mojo), 1, [self.file])
        self.assertEqual(code, 0, out)
        found = {"file": "p/a.mojo", "line": 4, "diagnostic": "bad"}
        self.assertEqual(
            self.stored(),
            [
                self.case("bad", **found),
                self.case("fine", "x_r01_1", accepted=True),
            ],
        )

    def test_an_error_of_another_file_is_no_result(self):
        files = {"main.mojo": "", "a.mojo": ""}
        result = {"line": 1, "diagnostic": "bad"}
        self.assertIsNone(rejections.located("/lib/b.mojo", result, files))
        self.assertEqual(
            rejections.located("/tmp/x/a.mojo", result, files),
            {"file": "a.mojo"} | result,
        )

    def test_the_same_line_agrees(self):
        self.write(self.case("x", file="p/a.mojo", line=2, diagnostic="bad"))
        self.assertEqual(self.check(says="syntax error: p/a.mojo:2: bad")[0], 0)
        code, out = self.check(says="syntax error: main.mojo:2: bad")
        self.assertEqual(code, 1)
        self.assertIn("the model a syntax error on main.mojo, line 2", out)

    def test_an_error_may_name_its_file(self):
        self.write(self.case("x", file="p/a.mojo", line=2, diagnostic="bad"))
        self.assertEqual(self.check(says="syntax error: line 2: bad")[0], 1)

    def test_another_line_or_no_syntax_error_disagrees(self):
        self.write(self.case("x", file="p/a.mojo", line=1, diagnostic="bad"))
        self.assertEqual(self.check(says="syntax error: p/a.mojo:2: bad")[0], 1)

    def test_files_and_a_template_do_not_mix(self):
        self.write({"name": "x_r01_0", "statements": ["x"]})
        with self.assertRaisesRegex(ValueError, "a template or files"):
            rejections.load([self.file])
        self.write({"name": "x_r01_0", "files": {"a.mojo": ""}})
        with self.assertRaisesRegex(ValueError, "has no file main.mojo"):
            rejections.load([self.file])


if __name__ == "__main__":
    unittest.main()
