"""Tests for scripts/check_verified_by.py.
Run by the verified-by-test hook."""

import os
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest import mock

from check_verified_by import FORM, errors, main

TEMPLATES = Path(__file__).resolve().parent.parent / ".github"


def body(*lines: str) -> str:
    text = "\n".join(lines)
    return f"## What changed\n\ntested: no\n\n## Verified by\n\n{text}\n\n## Checklist\n\n- [x] a\n"


class VerifiedBy(unittest.TestCase):
    def test_each_judge(self):
        for line in (
            "- proved: `soundness`",
            "- compiler-checked: tests/sweep/lists/, recorded here",
            "- tested: `scripts/test_x.py`",
            "- none: it changes documents only",
            "none: a revert",
            "* **tested**: the guards",
            "- **tested:** the guards",
            "- `tested`: the guards",
        ):
            with self.subTest(line=line):
                self.assertEqual(errors(body(line)), [])

    def test_several(self):
        self.assertEqual(errors(body("- proved: a", "- tested: b")), [])

    def test_text_that_goes_on_below(self):
        self.assertEqual(errors(body("- tested:", "  - `scripts/test_x.py`")), [])

    def test_no_section(self):
        for text in ("", "tested: x\n", "## Checked\n\n- tested: x\n"):
            with self.subTest(text=text):
                self.assertEqual(errors(text), [FORM])

    def test_no_judge(self):
        for line in ("", "I ran it.", "- checked: x", "- [ ] tested", "- untested: x"):
            with self.subTest(line=line):
                self.assertEqual(errors(body(line)), [FORM])

    def test_a_judge_outside_the_section(self):
        text = "## Verified by\n\n## Notes\n\n- tested: x\n"
        self.assertEqual(errors(text), [FORM])

    def test_a_judge_that_says_nothing(self):
        self.assertIn("`tested:`", errors(body("- tested:"))[0])
        self.assertIn("`none:`", errors(body("- none: ..."))[0])

    def test_none_beside_another(self):
        self.assertEqual(len(errors(body("- none: x", "- tested: y"))), 1)

    def test_comments_and_code_do_not_count(self):
        for lines in (
            ("<!--", "- tested: x", "-->"),
            ("<!-- - tested: x",),
            ("```", "- tested: x", "```"),
        ):
            with self.subTest(lines=lines):
                self.assertEqual(errors(body(*lines)), [FORM])

    def test_windows_line_ends(self):
        self.assertEqual(errors(body("- tested: x").replace("\n", "\r\n")), [])

    def test_the_template_fails_until_it_is_filled_in(self):
        text = (TEMPLATES / "pull_request_template.md").read_text()
        self.assertEqual(errors(text), [FORM])
        self.assertEqual(text.count("## Verified by\n"), 1)
        filled = text.replace("## Verified by\n", "## Verified by\n\n- tested: x\n")
        self.assertEqual(errors(filled), [])

    def test_the_form_of_a_pinned_statement(self):
        """Its judge is always the same, so the template names it."""
        text = (TEMPLATES / "PULL_REQUEST_TEMPLATE/pinned-statements.md").read_text()
        self.assertEqual(errors(text), [])


class Main(unittest.TestCase):
    def run_main(self, text: str) -> str:
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "body"
            file.write_text(text)
            err = StringIO()
            with (
                mock.patch.dict(os.environ, {"PR_BODY_FILE": str(file)}),
                redirect_stdout(StringIO()),
                redirect_stderr(err),
            ):
                try:
                    main()
                except SystemExit as e:
                    return f"{e.code}: {err.getvalue()}"
        return "0"

    def test_main(self):
        self.assertEqual(self.run_main(body("- tested: x")), "0")
        self.assertIn("1: error: the PR's body needs", self.run_main("x"))


if __name__ == "__main__":
    unittest.main()
