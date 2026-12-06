"""Tests of the pinned-statement check's rules (check_pinned_statements.py)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_pinned_statements import MANIFEST, judge, normalize

OLD = "def Allowed : Outcome → Prop\n  | .finished _ => True\n  | _ => False"
NEW = "def Allowed : Outcome → Prop\n  | .finished _ | .failed .outOfFuel _ => True\n  | _ => False"


def fact(fingerprint, source=OLD):
    return {"fingerprint": fingerprint, "source": source, "file": "f.lean", "line": 1}


def pins(*pairs):
    return [{"fingerprint": f, "source": s} for f, s in pairs]


NAME = "MojoGrimoire.Soundness.Allowed"
LEAN = "lean/MojoGrimoire/Soundness/Statement.lean"


class Judge(unittest.TestCase):
    def test_unchanged_statement_passes(self):
        manifest = {NAME: pins(("1", OLD))}
        self.assertEqual(judge(manifest, manifest, {NAME: fact("1")}, [LEAN]), [])

    def test_changed_statement_without_manifest_pr_fails(self):
        manifest = {NAME: pins(("1", OLD))}
        errors = judge(manifest, manifest, {NAME: fact("2", NEW)}, [LEAN])
        self.assertTrue(any("does not allow" in e for e in errors), errors)

    def test_changing_statement_and_manifest_together_fails(self):
        base = {NAME: pins(("1", OLD))}
        head = {NAME: pins(("1", OLD), ("2", NEW))}
        errors = judge(base, head, {NAME: fact("2", NEW)}, [LEAN, MANIFEST])
        self.assertTrue(any("does not allow" in e for e in errors), errors)
        self.assertTrue(any("may change only" in e for e in errors), errors)

    def test_manifest_only_pr_passes(self):
        base = {NAME: pins(("1", OLD))}
        head = {NAME: pins(("1", OLD), ("2", NEW))}
        self.assertEqual(judge(base, head, {NAME: fact("1")}, [MANIFEST]), [])

    def test_statement_pr_after_manifest_pr_passes(self):
        manifest = {NAME: pins(("1", OLD), ("2", NEW))}
        self.assertEqual(judge(manifest, manifest, {NAME: fact("2", NEW)}, [LEAN]), [])

    def test_dropping_an_old_fingerprint_passes_anywhere(self):
        base = {NAME: pins(("1", OLD), ("2", NEW))}
        head = {NAME: pins(("2", NEW))}
        self.assertEqual(
            judge(base, head, {NAME: fact("2", NEW)}, [LEAN, MANIFEST]), []
        )

    def test_dropping_the_current_fingerprint_fails(self):
        base = {NAME: pins(("1", OLD), ("2", NEW))}
        head = {NAME: pins(("2", NEW))}
        errors = judge(base, head, {NAME: fact("1")}, [MANIFEST])
        self.assertTrue(any("does not list" in e for e in errors), errors)

    def test_unpinning_with_other_changes_fails(self):
        base = {NAME: pins(("1", OLD))}
        errors = judge(base, {}, {NAME: fact("1")}, [LEAN, MANIFEST])
        self.assertTrue(any("may change only" in e for e in errors), errors)

    def test_unpinning_alone_passes(self):
        base = {NAME: pins(("1", OLD))}
        self.assertEqual(judge(base, {}, {NAME: fact("1")}, [MANIFEST]), [])

    def test_removed_declaration_fails(self):
        base = {NAME: pins(("1", OLD))}
        errors = judge(base, base, {NAME: None}, [LEAN])
        self.assertTrue(any("no longer exists" in e for e in errors), errors)

    def test_new_pin_passes_with_its_lean(self):
        head = {NAME: pins(("1", OLD))}
        self.assertEqual(judge({}, head, {NAME: fact("1")}, [LEAN, MANIFEST]), [])

    def test_new_pin_must_match_the_lean(self):
        head = {NAME: pins(("1", OLD))}
        errors = judge({}, head, {NAME: fact("3", NEW)}, [MANIFEST])
        self.assertTrue(any("does not list" in e for e in errors), errors)

    def test_stale_text_fails(self):
        manifest = {NAME: pins(("1", OLD))}
        errors = judge(manifest, manifest, {NAME: fact("1", NEW)}, [LEAN])
        self.assertTrue(any("stale" in e for e in errors), errors)

    def test_refreshing_text_passes_anywhere(self):
        base = {NAME: pins(("1", "def Allowed : Outcome → Prop | old text"))}
        head = {NAME: pins(("1", OLD))}
        self.assertEqual(judge(base, head, {NAME: fact("1")}, [LEAN, MANIFEST]), [])


class Normalize(unittest.TestCase):
    def test_ignores_doc_comment_and_layout(self):
        self.assertEqual(
            normalize("/-- A doc\ncomment. -/\ndef f :\n    Nat := 1"),
            normalize("def f : Nat := 1"),
        )

    def test_keeps_the_body(self):
        self.assertNotEqual(normalize(OLD), normalize(NEW))


if __name__ == "__main__":
    unittest.main()
