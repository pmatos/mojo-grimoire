"""Tests of scripts/conformance_input.py; test_conformance.py runs them."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

from conformance_cases import expand, store
from conformance_compiler import Result
from conformance_input import Input, input_file, input_of, run_with

SCRIPT = """
import os, sys
print(sys.argv[1:], sorted(os.environ), sorted(os.listdir()), sys.stdin.read())
for path, text in (("made/x", "new"), ("a", "changed")):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    open(path, "w").write(text)
os.path.exists("gone") and os.remove("gone")
"""


class Inputs(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_a_program_with_no_input_finds_none(self):
        self.assertEqual(input_of(self.root / "a.mojo"), Input())
        run, changed = run_with([sys.executable, "-c", "print(input())"], Input(), 60)
        self.assertIn("EOFError", run.stderr)
        self.assertEqual(changed, ())

    def test_a_run_finds_its_input_and_shows_what_it_changed(self):
        program = self.root / "a.mojo"
        data = {
            "stdin": "in",
            "args": ["7", ""],
            "env": {"X": "1"},
            "files": {"a": "old", "d/": "", "gone": {"latin1": "\xff"}},
        }
        input_file(program).write_text(json.dumps(data))
        given = input_of(program)
        self.assertEqual(given.files["gone"], b"\xff")
        command = [sys.executable, "-I", "-c", SCRIPT, *given.args]
        run, changed = run_with(command, given, 60)
        self.assertIn("['7', '']", run.stdout)
        self.assertIn("'X'", run.stdout)
        self.assertIn("['a', 'd', 'gone'] in", run.stdout)
        self.assertEqual(changed, (("a", "changed"), ("gone", None), ("made/x", "new")))

    def test_an_input_that_is_none_is_refused(self):
        for data in (
            {},
            {"input": ""},
            {"files": {"../a": ""}},
            {"files": {"/a": ""}},
            {"files": {"a/./b": ""}},
            {"env": {"A=B": ""}},
            {"args": [1]},
            {"stdin": 1},
        ):
            with self.subTest(data), self.assertRaises(ValueError):
                Input.from_json(data)

    def test_a_result_keeps_the_files_that_the_run_wrote(self):
        result = Result("finished", (), wrote=(("a", "x"), ("b", None)))
        data = result.to_json()
        self.assertEqual(data["wrote"], {"a": "x", "b": None})
        self.assertEqual(Result.from_json(data), result)
        self.assertNotIn("wrote", Result("finished", ()).to_json())
        self.assertNotEqual(result, Result("finished", ()))

    def test_a_case_keeps_its_input_when_it_is_recorded(self):
        (self.root / "t.template").write_text("def main():\n    $body\n")
        cases = self.root / "x.cases.json"
        case = {"name": "p", "statements": ["pass"], "input": {"stdin": "a"}}
        cases.write_text(json.dumps({"template": "t.template", "cases": [case]}))
        (program,) = expand(cases, self.root)
        self.assertEqual(input_of(program), Input(stdin=b"a"))
        self.assertTrue(store(program, Result("finished", ("a",)).to_json()))
        kept = json.loads(cases.read_text())["cases"][0]
        self.assertEqual(kept, case | {"outcome": "finished", "stdout": ["a"]})
