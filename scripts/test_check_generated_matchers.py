"""Tests for scripts/check_generated_matchers.py.

Run: python scripts/test_check_generated_matchers.py
"""

import io
import re
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path

import yaml
from check_generated_matchers import generated_matchers, main

REPO = Path(__file__).resolve().parent.parent


class GeneratedMatchers(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "A.lean"

    def found(self, text: str) -> list[tuple[int, int, str]]:
        self.path.write_text(text, encoding="utf-8")
        return generated_matchers(str(self.path))

    def run_main(self) -> tuple[int, str]:
        err = io.StringIO()
        with redirect_stderr(err):
            code = main([str(self.path)])
        return code, err.getvalue()

    def test_names_of_matchers_are_found_with_their_places(self):
        self.assertEqual(
            self.found(
                "theorem t : p := by\n"
                "  delta f f.match_1\n"
                "  rw [A.g.match_13, A.g.match_2.eq_1]\n"
            ),
            [(2, 12, ".match_1"), (3, 10, ".match_13"), (3, 24, ".match_2")],
        )

    def test_a_name_in_a_quotation_or_a_comment_is_found(self):
        self.assertEqual(len(self.found("-- see `f.match_1`\n#check `f.match_2\n")), 2)

    def test_other_names_and_matches_pass(self):
        self.assertEqual(
            self.found(
                "theorem list_matches : x = y := by\n"
                "  match_target\n"
                "  exact s.match_one (h.match_ x) match_1\n"
                "  match x with | .a => rfl\n"
            ),
            [],
        )

    def test_the_check_fails_and_names_the_rule(self):
        self.found("delta f.match_1\n")
        code, err = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn(f"{self.path}:1:8: `.match_1`", err)
        self.assertIn("ADR-2026-12-04-1042", err)

    def test_the_check_passes_without_output(self):
        self.found("theorem t : True := trivial\n")
        self.assertEqual(self.run_main(), (0, ""))


class HookScope(unittest.TestCase):
    """Which files `.pre-commit-config.yaml` gives the check."""

    def setUp(self):
        config = yaml.safe_load((REPO / ".pre-commit-config.yaml").read_text())
        self.hook = next(
            hook
            for repo in config["repos"]
            for hook in repo["hooks"]
            if hook["id"] == "no-generated-matchers"
        )

    def checked(self, path: str) -> bool:
        return bool(
            re.search(self.hook["files"], path)
            and not re.search(self.hook["exclude"], path)
        )

    def test_the_model_the_proofs_and_their_tests_are_checked(self):
        for path in (
            "lean/MojoGrimoire/Check/Stmt.lean",
            "lean/MojoGrimoireTest/Axioms.lean",
            "proofs/MojoGrimoireProofs/Check/CallExprCases.lean",
            "proofs/MojoGrimoireProofsTest/A.lean",
        ):
            self.assertTrue(self.checked(path), path)

    def test_other_files_are_not(self):
        for path in (
            "docs/decisions/lean-model.md",
            "docs/spec/MojoSpec/Check/Stmt.lean",
            "proofs-broken/MojoGrimoireProofs/A.lean",
            "lean/README.md",
        ):
            self.assertFalse(self.checked(path), path)

    def test_the_one_exception_still_names_a_matcher(self):
        path = "lean/MojoGrimoireTest/AxiomsBans.lean"
        self.assertFalse(self.checked(path))
        self.assertTrue(generated_matchers(str(REPO / path)))


if __name__ == "__main__":
    unittest.main()
