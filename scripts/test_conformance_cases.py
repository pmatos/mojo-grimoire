"""Tests of scripts/conformance_cases.py, and of how the recorder reads the
failures that name the library's source (#1331, #1332); test_conformance.py
runs them."""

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
from conformance_compiler import (
    EMPTY_TAKE,
    NEGATIVE_POWER,
    Result,
    failed_output,
)

PROGRAM = Path("/x/a.mojo")
POWER = f"ABORT: Mojo/stdlib/std/simd.mojo:4117:18: {NEGATIVE_POWER}"
TAKE = f"ABORT: Mojo/stdlib/std/collections/optional.mojo:791:18: {EMPTY_TAKE}"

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


class LibraryFailure(unittest.TestCase):
    def test_the_message_of_an_empty_take(self):
        self.assertEqual(
            EMPTY_TAKE,
            "`Optional.take()` called on empty `Optional`. Consider using "
            "`if optional:` to check whether the `Optional` is empty before "
            "calling `.take()`, or use `.or_else()` to provide a default value.",
        )

    def test_the_last_line_is_the_reason_and_not_output(self):
        for line, reason in ((POWER, NEGATIVE_POWER), (TAKE, EMPTY_TAKE)):
            for prior in ((), ("before",), (line,)):
                with self.subTest(line=line, prior=prior):
                    text = "\n".join((*prior, line)) + "\n"
                    self.assertEqual(failed_output(text, PROGRAM), (prior, reason))

    def test_the_message_of_a_text_function(self):
        for file, reason in (
            ("string/string_span", "codepoint index is out of bounds: -1"),
            ("string/string", "chr(1114112) is not a valid Unicode codepoint"),
            ("alloc", "Layout: `length` must be >= 0"),
        ):
            with self.subTest(reason=reason):
                line = f"ABORT: Mojo/stdlib/std/{file}.mojo:481:18: {reason}"
                self.assertEqual(
                    failed_output(f"a\n{line}\n", PROGRAM), (("a",), reason)
                )
                self.assertEqual(
                    failed_output(line + " x\n", PROGRAM), ((line + " x",), None)
                )

    def test_similar_text_is_ordinary_output(self):
        for line, source, number, word in (
            (POWER, "Mojo/stdlib/std/simd.mojo", "4117", "negative"),
            (TAKE, "Mojo/stdlib/std/collections/optional.mojo", "791", "empty"),
        ):
            for text in (
                line + "\nafter",
                "before " + line,
                line + "!",
                line.replace("ABORT:", "ERROR:"),
                line.replace(source, "/x/a.mojo"),
                line.replace(source, "Mojo/stdlib/std/../a.mojo"),
                line.replace(number, "0"),
                line.replace(word, "large"),
            ):
                with self.subTest(text=text):
                    self.assertEqual(
                        failed_output(text, PROGRAM), (tuple(text.splitlines()), None)
                    )


if __name__ == "__main__":
    unittest.main()
