"""Tests of scripts/conformance_cases.py; test_conformance.py runs them."""

import json
import tempfile
import unittest
from pathlib import Path

from conformance import SUITE, SWEEP, jobs_and_programs, name_of, programs, recorded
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

    def test_rejects_a_block_with_no_end(self):
        with self.assertRaises(ValueError):
            assemble("#each\n$body\n", ["x"])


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

    def test_two_files_cannot_list_one_name(self):
        self.write("b", ["two"])
        with self.assertRaises(ValueError):
            programs(self.root)

    def test_a_cases_file_names_its_programs_on_the_command_line(self):
        for root in (SUITE, SWEEP):
            path = next(iter(sorted(root.rglob("*.cases.json"))))
            listed = json.loads(path.read_text())["cases"]
            _, chosen = jobs_and_programs([str(path)], 1)
            self.assertEqual([p.stem for p in chosen], [c["name"] for c in listed])


if __name__ == "__main__":
    unittest.main()
