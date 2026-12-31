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
from conformance_cases import assemble, dumps, expand, main, store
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


class SeveralFiles(unittest.TestCase):
    """Programs of several files (#1817)."""

    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.cases = self.root / "area" / "a.cases.json"
        self.cases.parent.mkdir()

    def write(self, *cases):
        self.cases.write_text(dumps({"cases": list(cases)}))

    def test_each_program_has_a_directory_of_its_own(self):
        one = {"main.mojo": "import a\n", "a.mojo": "x\n"}
        two = {"p/__init__.mojo": "", "p/main.mojo": "y\n"}
        self.write(
            {"name": "one", "files": one},
            {"name": "two", "files": two, "entry": "p/main.mojo"},
        )
        found = programs(self.root)
        self.assertEqual(
            [name_of(p, self.root) for p in found], ["area/one", "area/two"]
        )
        self.assertEqual((found[0].parent / "a.mojo").read_text(), "x\n")
        self.assertEqual(found[1].read_text(), "y\n")
        self.assertFalse((found[1].parent / "a.mojo").exists())

    def test_record_keeps_the_files_and_the_place_of_the_error(self):
        fake = str(Path(__file__).resolve().with_name("fake_mojo.py"))
        good = {"name": "good", "files": {"main.mojo": 'print("seen")', "a.mojo": ""}}
        files = {"p/main.mojo": "# REJECT", "p/__init__.mojo": ""}
        bad = {"name": "bad", "files": files, "entry": "p/main.mojo"}
        self.write(good, bad)
        for _ in range(2):
            with redirect_stdout(io.StringIO()):
                code = record(["--mojo", fake, str(self.cases)], ruled={})
            self.assertEqual(code, 0)
            rows = json.loads(self.cases.read_text())["cases"]
            self.assertEqual(
                rows[0], good | {"outcome": "finished", "stdout": ["seen"]}
            )
            self.assertEqual({k: rows[1][k] for k in bad}, bad)
            self.assertEqual(rows[1]["at"], "p/main.mojo:1")
        self.assertEqual(recorded(programs(self.root)[1]).outcome, "rejected")

    def test_a_malformed_program_is_rejected(self):
        text = {"main.mojo": ""}
        for change in (
            {"files": {}},
            {"files": {"a.mojo": ""}},
            {"files": ["main.mojo"]},
            {"files": text | {"../a.mojo": ""}},
            {"files": text | {"/a.mojo": ""}},
            {"files": text | {"a.txt": ""}},
            {"files": text | {"a.mojo": None}},
            {"files": text, "entry": "b.mojo"},
            {"files": text, "statements": ["x"]},
            {"statements": ["x"]},
        ):
            self.write({"name": "n"} | change)
            with self.subTest(change), self.assertRaisesRegex(ValueError, "a.cases"):
                programs(self.root)
        self.cases.with_name("t.template").write_text("$body\n")
        self.cases.write_text(
            dumps({"template": "t.template", "cases": [{"name": "n", "files": text}]})
        )
        with self.assertRaisesRegex(ValueError, "beside a template"):
            programs(self.root)

    def test_a_program_is_printed_or_written_to_a_directory(self):
        self.write({"name": "n", "files": {"main.mojo": "m\n", "a.mojo": "x\n"}})
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(main([str(self.cases), "n"]), 0)
        self.assertEqual(out.getvalue(), "# main.mojo\nm\n\n# a.mojo\nx\n\n")
        target = self.root / "out"
        self.assertEqual(main([str(self.cases), "n", str(target)]), 0)
        self.assertEqual((target / "a.mojo").read_text(), "x\n")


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
            ("utils/variant", "taking the wrong type!"),
            ("utils/variant", "taking out the wrong type!"),
            ("utils/variant", "Variant.deinit_with: wrong variant type"),
        ):
            with self.subTest(reason=reason):
                line = f"ABORT: Mojo/stdlib/std/{file}.mojo:481:18: {reason}"
                self.assertEqual(
                    failed_output(f"a\n{line}\n", PROGRAM), (("a",), reason)
                )
                self.assertEqual(
                    failed_output(line + " x\n", PROGRAM), ((line + " x",), None)
                )

    def test_the_message_of_a_missing_c_function(self):
        at = "ABORT: Mojo/stdlib/std/ffi/__init__.mojo:798:18: "
        for name in ("nosuch", "", " ", 'a "b" é', "f: g(1).*"):
            reason = f"symbol not found: {name}"
            for prior in ((), ("a",), (at + reason,), (reason,)):
                with self.subTest(name=name, prior=prior):
                    text = "\n".join((*prior, at + reason)) + "\n"
                    self.assertEqual(failed_output(text, PROGRAM), (prior, reason))
        line = at + "symbol not found: nosuch"
        for text in (
            "symbol not found: nosuch",
            line + "\nafter",
            "before " + line,
            line + "\0",
            line.replace("found: ", "found"),
            line.replace("symbol", "a symbol"),
            line.replace("Mojo/stdlib/std/ffi/__init__.mojo", "/x/a.mojo"),
        ):
            with self.subTest(text=text):
                self.assertEqual(
                    failed_output(text, PROGRAM), (tuple(text.splitlines()), None)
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
