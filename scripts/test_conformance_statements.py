"""Tests of scripts/conformance_statements.py against stand-ins for the model
and the compiler; test_conformance.py runs them."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import conformance_statements as cs
from conformance_cases import expand

MOJO = str(Path(__file__).parent / "fake_mojo.py")

# Finishes with the program's PRINT lines, as fake_mojo.py does, and rejects a
# program that holds REJECT; a variant of it is wrong about some programs.
MODEL = """\
#!/usr/bin/env python3
import json, sys
if sys.argv[1] == "statements":
    for s in {made!r}:
        print(json.dumps(s))
    sys.exit()
text = open(sys.argv[1]).read()
if "NOISY" in text and {wrong!r} in text:
    sys.exit("crash")
if 'print("ok")' in text:
    print("ok")
if "OUTSIDE" in text or "UNREAD" in text and {wrong!r} in text:
    print("syntax", file=sys.stderr)
    sys.exit(3)
if "REJECT" in text and {wrong!r} not in text:
    print("rejected: uninitializedUse in main", file=sys.stderr)
    sys.exit(1)
for line in text.splitlines():
    if "PRINT " in line and {wrong!r} not in line:
        print(line.split("PRINT ", 1)[1])
"""


AGREED = "1 statements, 0 outside the subset, 0 crash the model, 0 disagree\n"


class Statements(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.corpus = self.root / "corpus"
        self.corpus.mkdir()
        (self.root / "generated").mkdir()
        for name in cs.TEMPLATES.values():
            (self.root / "generated" / name).write_text("#each\n$body\n#end\n")
        for name, value in (("SUITE", self.root), ("CORPUS", self.corpus)):
            p = patch.object(cs, name, value)
            p.start()
            self.addCleanup(p.stop)

    def model(self, name, wrong="no such text", made=()):
        path = self.root / name
        path.write_text(MODEL.format(wrong=wrong, made=list(made)))
        path.chmod(0o755)
        return str(path)

    def run_main(self, *args):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = cs.main([str(a) for a in args])
        return code, out.getvalue(), err.getvalue()

    def fresh(self, model, *args):
        return self.run_main(
            "fresh", "--kind", "runs", "--seed", 0, "--count", 9, "--head", model, *args
        )

    def test_fresh_lists_and_writes_what_disagrees(self):
        made = ["# PRINT a", "# PRINT b", "# PRINT a", "# OUTSIDE", "# REJECT"]
        file = self.root / "found.cases.json"
        model = self.model("m", wrong="PRINT b", made=made)
        code, out, _ = self.fresh(model, "--mojo", MOJO, "--out", file)
        self.assertEqual(code, 1)
        self.assertIn("# PRINT b: output", out)
        self.assertIn(
            "4 statements, 1 outside the subset, 0 crash the model, 1 disagree", out
        )
        data = json.loads(file.read_text())
        self.assertEqual([c["statements"] for c in data["cases"]], [["# PRINT b"]])
        self.assertNotIn("class", data["cases"][0])
        self.assertEqual(data["cases"][0]["stdout"], ["b"])
        self.assertEqual(data["template"], "generated/run.template")
        self.assertEqual(data["cases"][0]["name"], "fresh_runs_0_001")
        self.assertEqual(self.fresh(model, "--mojo", MOJO, "--out", file)[0], 2)

    def test_fresh_writes_a_file_that_the_suite_reads(self):
        file = self.root / "generated" / "found.cases.json"
        model = self.model("m", wrong="PRINT b", made=["# PRINT b"])
        self.fresh(model, "--mojo", MOJO, "--out", file)
        self.assertEqual(len(expand(file, self.root)), 1)

    def test_fresh_agrees(self):
        code, out, _ = self.fresh(self.model("m", made=["# PRINT a"]), "--mojo", MOJO)
        self.assertEqual((code, out), (0, AGREED))

    def test_fresh_against_a_base_compares_only_what_changed(self):
        made = ["# PRINT a", "# PRINT b"]
        head, base = self.model("head", made=made), self.model("base", wrong="PRINT b")
        code, out, _ = self.fresh(head, "--base", base)
        self.assertEqual(code, 0)
        self.assertIn("1 differ from the base", out)
        self.assertIn("# PRINT b: base", out)
        self.assertNotIn("# PRINT a", out)
        code, out, _ = self.fresh(head, "--base", base, "--mojo", MOJO)
        self.assertEqual(code, 0)
        self.assertIn("1 differ from the base, 0 crash the model, 0 disagree", out)

    def test_fresh_fails_when_the_compiler_does_not_build(self):
        model = self.model("m", made=["# CRASH -o"])
        code, out, err = self.fresh(model, "--mojo", MOJO)
        self.assertEqual(code, 1)
        self.assertIn("1 not built", out)
        self.assertIn("the compiler failed", err)

    def test_fresh_against_a_base_keeps_what_the_head_no_longer_reads(self):
        made = ["# PRINT a UNREAD"]
        head, base = self.model("head", wrong="UNREAD", made=made), self.model("base")
        _, out, _ = self.fresh(head, "--base", base)
        self.assertIn("1 differ from the base", out)
        self.assertEqual(self.fresh(head, "--base", base, "--mojo", MOJO)[0], 1)

    def test_fresh_fails_when_both_builds_crash(self):
        model = self.model("m", wrong="NOISY", made=["# PRINT NOISY"])
        code, out, _ = self.fresh(model, "--base", model)
        self.assertEqual(code, 1)
        self.assertIn("0 differ from the base, 1 crash the model", out)

    def test_fresh_against_a_base_compares_the_class(self):
        head, base = self.model("head", made=["# REJECT a"]), self.model("base")
        path = Path(base)
        path.write_text(path.read_text().replace("uninitializedUse", "typeMismatch"))
        self.assertIn("1 differ from the base", self.fresh(head, "--base", base)[1])

    def test_fresh_says_what_it_leaves_out_of_the_file(self):
        file = self.root / "found.cases.json"
        model = self.model("m", made=["# REJECT a"])
        with patch.object(cs, "load_patterns", return_value=[]):
            code, out, _ = self.fresh(model, "--mojo", MOJO, "--out", file)
        self.assertEqual(code, 1)
        self.assertIn("1 with no class are not in", out)
        self.assertFalse(file.exists())

    def test_a_run_that_raises_is_an_error(self):
        for error in (OSError("x"), cs.subprocess.TimeoutExpired("x", 1)):

            def run(_program, error=error):
                raise error

            self.assertEqual(cs.results("runs", ["x"], run, 1)[0].outcome, "error")

    def test_a_failed_generator_is_an_error(self):
        with self.assertRaisesRegex(ValueError, "made no statements"):
            cs.generate(Path("/bin/false"), "runs", 0, 1)

    def test_a_compiler_that_does_not_run_compares_nothing(self):
        self.write_corpus("uninitializedUse", ["# REJECT a"])
        model = self.model("m", made=["# PRINT a"])
        for args in (
            ("record",),
            ("fresh", "--kind", "runs", "--seed", 0, "--count", 1),
        ):
            head = () if args == ("record",) else ("--head", model)
            code, _, err = self.run_main(*args, *head, "--mojo", "/bin/false")
            self.assertEqual(code, 2)
            self.assertIn("does not build and run", err)

    def test_fresh_fails_when_nothing_was_compared(self):
        for made in ([], ["# OUTSIDE"]):
            self.assertEqual(
                self.fresh(self.model("m", made=made), "--mojo", MOJO)[0], 2
            )

    def test_a_model_that_does_not_run_compares_nothing(self):
        self.write_corpus("uninitializedUse", ["# REJECT a"])
        good = self.model("good", made=["# PRINT a"])
        for args in (("--head", "/none"), ("--head", good, "--base", "/none")):
            self.assertEqual(self.run_main("corpus", *args)[0], 2)
        self.assertEqual(self.fresh(good, "--base", "/none")[0], 2)

    def test_generate_passes_the_kind_and_the_seeds(self):
        path = self.root / "echo"
        path.write_text('#!/bin/sh\nprintf \'"%s"\\n\' "$*"\n')
        path.chmod(0o755)
        self.assertEqual(
            cs.generate(path, "runs", 7, 3),
            ["statements --kind runs --seed 7 --count 3"],
        )

    def test_each_kind_has_its_own_setup(self):
        for kind, name in cs.TEMPLATES.items():
            (self.root / "generated" / name).write_text(
                f"# {kind}\n#each\n$body\n#end\n"
            )
            found = cs.results(kind, ["x"], lambda p: p.read_text(), 1)
            self.assertEqual(found, [f"# {kind}\nx\n"])

    def test_fresh_needs_something_to_compare_with(self):
        self.assertEqual(self.fresh(self.model("m"))[0], 2)
        base = self.model("base")
        self.assertEqual(self.fresh(base, "--base", base, "--out", "x")[0], 2)

    def write_corpus(self, error_class, statements):
        for n, text in enumerate(cs.shards(error_class, statements), 1):
            (self.corpus / f"{error_class}_{n:02}.json").write_text(text)

    def test_shards_stay_in_the_budget_and_lose_nothing(self):
        statements = [f"print({n}, 'é')" for n in range(3000)]
        self.write_corpus("typeMismatch", statements)
        files = sorted(self.corpus.iterdir())
        self.assertGreater(len(files), 2)
        self.assertTrue(all(f.stat().st_size <= 20_000 for f in files))
        self.assertEqual([s for f in files for s in cs.load(f)[1]], statements)

    def test_corpus_counts_and_lists_what_the_base_had_right(self):
        self.write_corpus("uninitializedUse", ["# REJECT a", "# REJECT b"])
        good, bad = self.model("good"), self.model("bad", wrong="REJECT b")
        code, out, _ = self.run_main("corpus", "--head", bad)
        self.assertEqual((code, out), (0, "2 statements: 1 agree, 1 disagree\n"))
        code, out, _ = self.run_main("corpus", "--head", bad, "--base", good)
        self.assertEqual(code, 1)
        self.assertIn("lost: # REJECT b: expected uninitializedUse", out)
        self.assertIn("0 fixed, 1 lost", out)
        code, out, _ = self.run_main("corpus", "--head", good, "--base", bad)
        self.assertEqual(code, 0)
        self.assertIn("1 fixed, 0 lost", out)

    def test_corpus_counts_only_the_recorded_class_as_right(self):
        self.write_corpus("typeMismatch", ["# REJECT a"])
        _, out, _ = self.run_main("corpus", "--head", self.model("m"))
        self.assertEqual(out, "1 statements: 0 agree, 1 disagree\n")

    def test_corpus_uses_the_setup_of_the_errors(self):
        self.write_corpus("uninitializedUse", ["# a"])
        errors = self.root / "generated" / cs.TEMPLATES["errors"]
        errors.write_text("# REJECT\n" + errors.read_text())
        _, out, _ = self.run_main("corpus", "--head", self.model("m"))
        self.assertIn("1 agree", out)

    def test_corpus_fails_when_it_is_empty(self):
        self.assertEqual(self.run_main("corpus", "--head", self.model("m"))[0], 2)

    def test_record_moves_a_statement_to_its_class(self):
        self.write_corpus("typeMismatch", ["# REJECT a"])
        code, out, _ = self.run_main("record", "--mojo", MOJO)
        self.assertEqual((code, out), (0, "1 uninitializedUse\n"))
        self.assertEqual(
            [f.name for f in self.corpus.iterdir()], ["uninitializedUse_01.json"]
        )

    def test_record_writes_nothing_when_a_statement_is_accepted(self):
        self.write_corpus("typeMismatch", ["# REJECT a", "# PRINT b"])
        code, _, err = self.run_main("record", "--mojo", MOJO)
        self.assertEqual(code, 1)
        self.assertIn("# PRINT b", err)
        self.assertEqual(
            cs.load(self.corpus / "typeMismatch_01.json")[1][1], "# PRINT b"
        )

    def test_record_writes_nothing_without_a_class(self):
        self.write_corpus("typeMismatch", ["# REJECT a"])
        with patch.object(cs, "load_patterns", return_value=[]):
            code, _, err = self.run_main("record", "--mojo", MOJO)
        self.assertEqual(code, 1)
        self.assertIn("needs a pattern", err)
        self.assertIn("uninitialized value", err)

    def test_record_says_that_a_failed_build_must_run_again(self):
        self.write_corpus("typeMismatch", ["# CRASH -o"])
        code, _, err = self.run_main("record", "--mojo", MOJO)
        self.assertEqual(code, 1)
        self.assertIn("run this again", err)

    def test_record_stops_at_once_beside_a_leftover(self):
        self.write_corpus("typeMismatch", ["# REJECT a"])
        for end in (".new", ".old"):
            left = self.corpus.with_name("corpus" + end)
            left.mkdir()
            with patch.object(cs, "results") as run:
                code, _, err = self.run_main("record", "--mojo", MOJO)
            run.assert_not_called()
            self.assertEqual(code, 2)
            self.assertIn("interrupted run", err)
            left.rmdir()

    def test_record_leaves_a_whole_copy_when_the_swap_fails(self):
        self.write_corpus("typeMismatch", ["# REJECT a"])
        rename = Path.rename

        def fail(path, target):
            if path.name == "corpus.new":
                raise OSError("no")
            return rename(path, target)

        with patch.object(Path, "rename", fail):
            self.assertEqual(self.run_main("record", "--mojo", MOJO)[0], 2)
        self.assertEqual(len(list(self.corpus.with_name("corpus.old").iterdir())), 1)

    def test_record_keeps_the_corpus_when_a_write_fails(self):
        self.write_corpus("typeMismatch", ["# REJECT a"])
        with patch.object(cs, "shards", side_effect=OSError("disk full")):
            self.assertEqual(self.run_main("record", "--mojo", MOJO)[0], 2)
        self.assertEqual(len(list(self.corpus.iterdir())), 1)


if __name__ == "__main__":
    unittest.main()
