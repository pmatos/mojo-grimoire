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
if "OUTSIDE" in text:
    print("syntax", file=sys.stderr)
    sys.exit(3)
if "REJECT" in text and {wrong!r} not in text:
    print("rejected: uninitializedUse in main", file=sys.stderr)
    sys.exit(1)
for line in text.splitlines():
    if "PRINT " in line and {wrong!r} not in line:
        print(line.split("PRINT ", 1)[1])
"""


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
        self.assertIn("4 statements, 1 outside the subset, 1 disagree", out)
        data = json.loads(file.read_text())
        self.assertEqual([c["statements"] for c in data["cases"]], [["# PRINT b"]])
        self.assertEqual(data["cases"][0]["stdout"], ["b"])
        self.assertEqual(data["template"], "run.template")

    def test_fresh_writes_a_file_that_the_suite_reads(self):
        file = self.root / "generated" / "found.cases.json"
        model = self.model("m", wrong="PRINT b", made=["# PRINT b"])
        self.fresh(model, "--mojo", MOJO, "--out", file)
        self.assertEqual(len(expand(file, self.root)), 1)

    def test_fresh_agrees(self):
        code, out, _ = self.fresh(self.model("m", made=["# PRINT a"]), "--mojo", MOJO)
        self.assertEqual(
            (code, out), (0, "1 statements, 0 outside the subset, 0 disagree\n")
        )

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
        self.assertIn("1 differ from the base, 0 disagree", out)

    def test_fresh_fails_when_the_compiler_does_not_build(self):
        model = self.model("m", made=["# CRASH -o"])
        code, out, err = self.fresh(model, "--mojo", MOJO)
        self.assertEqual(code, 1)
        self.assertIn("1 not built", out)
        self.assertIn("the compiler failed", err)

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


if __name__ == "__main__":
    unittest.main()
