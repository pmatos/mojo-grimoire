"""Tests of scripts/conformance_cases.py; test_conformance.py runs them."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from conformance import (
    SUITE,
    SWEEP,
    jobs_and_programs,
    name_of,
    programs,
    record,
    recorded,
)
from conformance_cases import assemble, dumps, expand, store
from conformance_compiler import Result

TEMPLATE = """\
#each
def t$n():
    $body
#end
def main():
#each
    t$n()
#end
"""


class Assembly(unittest.TestCase):
    def test_repeats_each_block_and_indents_statements(self):
        self.assertEqual(
            assemble(TEMPLATE, ["print(1)", "if x:\n    f()"]),
            "def t0():\n    print(1)\ndef t1():\n    if x:\n        f()\n"
            "def main():\n    t0()\n    t1()\n",
        )

    def test_rejects_a_block_with_no_end_or_no_statement(self):
        for template in ("#each\n$body\n", "#each\nx $body\n#end\n"):
            with self.assertRaises(ValueError):
                assemble(template, ["x"])


class Cases(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        (self.root / "area").mkdir()
        (self.root / "area" / "t.template").write_text(TEMPLATE)
        self.cases = self.write("a", ["one", "two"])

    def write(self, file, names):
        path = self.root / "area" / f"{file}.cases.json"
        cases = [{"name": n, "statements": [f"print('{n}')"]} for n in names]
        path.write_text(dumps({"template": "t.template", "cases": cases}))
        return path

    def test_programs_are_named_by_their_place_in_the_suite(self):
        found = programs(self.root)
        self.assertEqual(
            [name_of(p, self.root) for p in found], ["area/one", "area/two"]
        )
        self.assertIn("print('two')", found[1].read_text())
        self.assertIsNone(recorded(found[0]))

    def test_a_stored_result_is_read_again_and_changes_only_its_row(self):
        before = self.cases.read_text().splitlines()
        result = Result("rejected", (), "typeMismatch", "no")
        self.assertTrue(store(expand(self.cases, self.root)[1], result.to_json()))
        read = recorded(expand(self.cases, self.root)[1])
        self.assertEqual((read.outcome, read.error_class), ("rejected", "typeMismatch"))
        after = self.cases.read_text().splitlines()
        self.assertEqual((after[:2], after[3:]), (before[:2], before[3:]))
        self.assertEqual(json.loads(after[2])["diagnostic"], "no")
        self.assertNotIn("stdout", json.loads(after[2]))

    def test_a_program_of_its_own_is_not_stored(self):
        self.assertFalse(store(self.root / "area" / "other.mojo", {}))

    def test_a_name_is_listed_once(self):
        for file, names in (("b", ["two"]), ("c", ["x", "x"]), ("d", []), ("e", ["f"])):
            (self.root / "area" / "f.mojo").write_text("")
            path = self.write(file, names)
            with self.assertRaisesRegex(ValueError, f"{file}.cases.json"):
                programs(self.root)
            path.unlink()

    def test_a_malformed_row_is_rejected(self):
        for change in (
            {"name": "../x"},
            {"name": 3},
            {"statements": []},
            {"statements": [None]},
        ):
            path = self.write("m", ["n"])
            data = json.loads(path.read_text())
            data["cases"][0].update(change)
            path.write_text(json.dumps(data))
            with self.subTest(change), self.assertRaisesRegex(ValueError, "m.cases"):
                programs(self.root)
            path.unlink()

    def test_record_saves_what_the_compiler_prints(self):
        fake = str(Path(__file__).resolve().with_name("fake_mojo.py"))
        cases = self.write("g", ["kept"])
        data = json.loads(cases.read_text())
        data["cases"][0]["statements"] = ['print("seen")', "# PRINT again"]
        cases.write_text(dumps(data))
        with redirect_stdout(io.StringIO()):
            self.assertEqual(record(["--mojo", fake, str(cases)], ruled={}), 0)
        row = json.loads(cases.read_text())["cases"][0]
        self.assertEqual(
            (row["outcome"], row["stdout"]), ("finished", ["again", "seen"])
        )
        self.assertEqual(row["statements"], data["cases"][0]["statements"])

    def test_a_cases_file_names_its_programs_on_the_command_line(self):
        for root in (SUITE, SWEEP):
            path = next(iter(sorted(root.rglob("*.cases.json"))), None)
            if path is None:
                continue
            listed = json.loads(path.read_text())["cases"]
            area = path.parent.relative_to(root)
            _, chosen = jobs_and_programs([str(path)], 1)
            self.assertEqual(
                [name_of(p, root) for p in chosen],
                [f"{area}/{c['name']}" for c in listed],
            )


if __name__ == "__main__":
    unittest.main()
