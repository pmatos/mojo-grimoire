"""Tests of the pinned-statement check's rules (check_pinned_statements.py)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_pinned_statements import MANIFEST, judge, judge_approved, normalize

MANIFEST_FILE = MANIFEST + "/Soundness.json"

OLD = "def Allowed : Outcome → Prop\n  | .finished _ => True\n  | _ => False"
NEW = "def Allowed : Outcome → Prop\n  | .finished _ | .failed .outOfFuel _ => True\n  | _ => False"
NAME = "MojoGrimoire.Soundness.Allowed"
HELPER = "MojoGrimoire.Core.isTempName"
EXE = "MojoGrimoire.Check.checkProgram"
LEAN = "lean/MojoGrimoire/Soundness/Statement.lean"


def fact(fingerprint, source=OLD, refs=()):
    return {
        "fingerprint": fingerprint,
        "source": source,
        "file": "f.lean",
        "line": 1,
        "refs": list(refs),
    }


def manifest(unpinned=(), **pinned):
    """A manifest that pins `NAME` (keyword `name`) or `HELPER` (keyword
    `helper`) with the given (fingerprint, text) pairs."""
    keys = {"name": NAME, "helper": HELPER}
    return {
        "pinned": {
            keys[k]: [{"fingerprint": f, "source": s} for f, s in pairs]
            for k, pairs in pinned.items()
        },
        "unpinned": list(unpinned),
    }


EMPTY = manifest()


class Judge(unittest.TestCase):
    def test_unchanged_statement_passes(self):
        m = manifest(name=[("1", OLD)])
        self.assertEqual(judge(m, m, {NAME: fact("1")}, [LEAN]), [])

    def test_changed_statement_without_manifest_pr_fails(self):
        m = manifest(name=[("1", OLD)])
        errors = judge(m, m, {NAME: fact("2", NEW)}, [LEAN])
        self.assertTrue(any("does not list" in e for e in errors), errors)

    def test_changing_statement_and_manifest_together_fails(self):
        base = manifest(name=[("1", OLD)])
        head = manifest(name=[("1", OLD), ("2", NEW)])
        errors = judge(base, head, {NAME: fact("2", NEW)}, [LEAN, MANIFEST_FILE])
        self.assertTrue(any("base's manifest does not list" in e for e in errors))
        self.assertTrue(any("may change only" in e for e in errors), errors)

    def test_manifest_only_pr_passes(self):
        base = manifest(name=[("1", OLD)])
        head = manifest(name=[("1", OLD), ("2", NEW)])
        self.assertEqual(judge(base, head, {NAME: fact("1")}, [MANIFEST_FILE]), [])

    def test_statement_pr_after_manifest_pr_passes(self):
        m = manifest(name=[("1", OLD), ("2", NEW)])
        self.assertEqual(judge(m, m, {NAME: fact("2", NEW)}, [LEAN]), [])

    def test_approved_text_is_tied_to_its_fingerprint(self):
        # The human approved "benign" for fingerprint 2; the Lean PR may
        # not swap in other text for it.
        base = manifest(name=[("1", OLD), ("2", "benign")])
        head = manifest(name=[("1", OLD), ("2", "weak")])
        errors = judge(base, head, {NAME: fact("2", "weak")}, [LEAN, MANIFEST_FILE])
        self.assertTrue(any("base's manifest does not list" in e for e in errors))

    def test_new_text_for_a_fingerprint_needs_a_manifest_pr(self):
        base = manifest(name=[("1", OLD)])
        head = manifest(name=[("1", OLD), ("1", OLD + " -- note")])
        self.assertEqual(judge(base, head, {NAME: fact("1")}, [MANIFEST_FILE]), [])
        head = manifest(name=[("1", OLD), ("1", OLD.replace("True", "False"))])
        errors = judge(base, head, {NAME: fact("1")}, [LEAN, MANIFEST_FILE])
        self.assertTrue(any("may change only" in e for e in errors), errors)

    def test_dropping_an_old_statement_passes_anywhere(self):
        base = manifest(name=[("1", OLD), ("2", NEW)])
        head = manifest(name=[("2", NEW)])
        self.assertEqual(
            judge(base, head, {NAME: fact("2", NEW)}, [LEAN, MANIFEST_FILE]), []
        )

    def test_dropping_the_current_statement_fails(self):
        base = manifest(name=[("1", OLD), ("2", NEW)])
        head = manifest(name=[("2", NEW)])
        errors = judge(base, head, {NAME: fact("1")}, [MANIFEST_FILE])
        self.assertTrue(any("entry in" in e for e in errors), errors)

    def test_unpinning_with_other_changes_fails(self):
        base = manifest(name=[("1", OLD)])
        errors = judge(base, EMPTY, {NAME: fact("1")}, [LEAN, MANIFEST_FILE])
        self.assertTrue(any("may change only" in e for e in errors), errors)

    def test_unpinning_alone_passes(self):
        base = manifest(name=[("1", OLD)])
        self.assertEqual(judge(base, EMPTY, {NAME: fact("1")}, [MANIFEST_FILE]), [])

    def test_removed_declaration_fails(self):
        base = manifest(name=[("1", OLD)])
        errors = judge(base, base, {NAME: None}, [LEAN])
        self.assertTrue(any("no longer exists" in e for e in errors), errors)

    def test_new_pin_passes_with_its_lean(self):
        head = manifest(name=[("1", OLD)])
        self.assertEqual(
            judge(EMPTY, head, {NAME: fact("1")}, [LEAN, MANIFEST_FILE]), []
        )

    def test_new_pin_must_match_the_lean(self):
        head = manifest(name=[("1", OLD)])
        errors = judge(EMPTY, head, {NAME: fact("3", NEW)}, [MANIFEST_FILE])
        self.assertTrue(any("entry in" in e for e in errors), errors)

    def test_new_pin_may_not_preapprove_other_statements(self):
        head = manifest(name=[("1", OLD), ("2", NEW)])
        errors = judge(EMPTY, head, {NAME: fact("1")}, [LEAN, MANIFEST_FILE])
        self.assertTrue(any("first time" in e for e in errors), errors)

    def test_stale_text_fails(self):
        m = manifest(name=[("1", OLD)])
        errors = judge(m, m, {NAME: fact("1", NEW)}, [LEAN])
        self.assertTrue(any("does not list" in e for e in errors), errors)

    def test_unlisted_reference_fails(self):
        m = manifest(name=[("1", OLD)])
        errors = judge(m, m, {NAME: fact("1", refs=[HELPER])}, [LEAN])
        self.assertTrue(any("neither pins" in e for e in errors), errors)

    def test_pinned_or_unpinned_references_pass(self):
        m = manifest(unpinned=[EXE], name=[("1", OLD)], helper=[("5", "def h")])
        facts = {NAME: fact("1", refs=[HELPER, EXE]), HELPER: fact("5", "def h")}
        self.assertEqual(judge(m, m, facts, [LEAN]), [])

    def test_unpinning_a_reference_with_other_changes_fails(self):
        base = manifest(name=[("1", OLD)])
        head = manifest(unpinned=[HELPER], name=[("1", OLD)])
        facts = {NAME: fact("1", refs=[HELPER])}
        errors = judge(base, head, facts, [LEAN, MANIFEST_FILE])
        self.assertTrue(any("may change only" in e for e in errors), errors)
        self.assertEqual(judge(base, head, facts, [MANIFEST_FILE]), [])

    def test_pinned_and_unpinned_fails(self):
        m = manifest(unpinned=[NAME], name=[("1", OLD)])
        errors = judge(m, m, {NAME: fact("1")}, [LEAN])
        self.assertTrue(any("both pinned and unpinned" in e for e in errors))

    def test_first_manifest_may_come_with_other_changes(self):
        head = manifest(unpinned=[EXE], name=[("1", OLD)])
        facts = {NAME: fact("1", refs=[EXE])}
        self.assertEqual(judge(None, head, facts, [LEAN, MANIFEST_FILE]), [])
        errors = judge(EMPTY, head, facts, [LEAN, MANIFEST_FILE])
        self.assertTrue(any("may change only" in e for e in errors), errors)


class JudgeApproved(unittest.TestCase):
    def errors(self, facts, path=MANIFEST_FILE, **pinned):
        return judge_approved({path: manifest(**pinned)}, facts)[0]

    def test_approved_text_passes_whatever_its_fingerprint(self):
        self.assertEqual(self.errors({NAME: fact("2")}, name=[("1", OLD)]), [])

    def test_any_listed_statement_passes(self):
        facts = {NAME: fact("1", NEW)}
        self.assertEqual(self.errors(facts, name=[("1", OLD), ("2", NEW)]), [])

    def test_changed_text_fails(self):
        errors = self.errors({NAME: fact("1", NEW)}, name=[("1", OLD)])
        self.assertTrue(any("as the human approved" in e for e in errors), errors)

    def test_changed_comment_passes(self):
        facts = {NAME: fact("1", "/-- Doc. -/\n" + OLD)}
        self.assertEqual(self.errors(facts, name=[("1", OLD)]), [])

    def test_missing_declaration_fails(self):
        errors = self.errors({NAME: None}, name=[("1", OLD)])
        self.assertTrue(any("does not exist" in e for e in errors), errors)

    def test_the_models_own_areas_do_not_count(self):
        files = {
            MANIFEST_FILE: manifest(name=[("1", OLD)]),
            MANIFEST + "/Core.json": manifest(helper=[("5", "def h")]),
        }
        facts = {NAME: fact("1"), HELPER: fact("6", "def other")}
        self.assertEqual(judge_approved(files, facts), ([], 1))

    def test_no_soundness_statement_fails(self):
        path = MANIFEST + "/Core.json"
        errors = self.errors(
            {HELPER: fact("5", "def h")}, path, helper=[("5", "def h")]
        )
        self.assertTrue(any("pins a statement" in e for e in errors), errors)


class Normalize(unittest.TestCase):
    def test_ignores_comments_and_layout(self):
        self.assertEqual(
            normalize("/-- A doc\ncomment. -/\ndef f :\n    Nat := 1 -- one"),
            normalize("def f : Nat := 1"),
        )

    def test_keeps_the_body(self):
        self.assertNotEqual(normalize(OLD), normalize(NEW))


if __name__ == "__main__":
    unittest.main()
