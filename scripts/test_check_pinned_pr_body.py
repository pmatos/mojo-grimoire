"""Tests of the check of a pinned-statement PR's body (check_pinned_pr_body.py)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_pinned_pr_body import judge, names_whole, sections, stated

F = "MojoGrimoire.Soundness.ListFunctions"
V1 = F + ".v1"
CONTAINS = V1 + ".contains"
OLD = "def ListFunctions (prog : Program) : Prop := ok prog"
ALIAS = "def ListFunctions : Program → Prop := ListFunctions.v1"
WIDER = "def ListFunctions.v1 (prog : Program) : Prop := ok prog ∨ more prog"
THEOREM = f"theorem {CONTAINS} :\n  ∀ (prog : Program), {F} prog → {V1} prog"
ALLOWED = "MojoGrimoire.Soundness.Allowed"


def entry(fingerprint, source):
    return {"fingerprint": fingerprint, "source": source}


def manifest(**pinned):
    return {"pinned": pinned, "unpinned": []}


BASE = manifest(
    **{
        F: [entry("1", OLD)],
        V1: [entry("2", WIDER)],
        CONTAINS: [entry("3", THEOREM)],
    }
)
HEAD = manifest(
    **{
        F: [entry("1", OLD), entry("4", ALIAS)],
        V1: [entry("2", WIDER)],
        CONTAINS: [entry("3", THEOREM)],
    }
)

MOJO = "```mojo\ndef main():\n    pass\n```\n"
BODY = f"""<!-- a comment that says ### Why -->
### What it now covers

Lists of `Bool` too.

### Newly covered

{MOJO}
{MOJO}

### Still excluded

{MOJO}

### Only grows

`ListFunctions.v1.contains`, pinned by #700.

### Conformance programs

`ListFunctions`: 120 → `ListFunctions.v1`: 145.

### Why

Part of #36.
"""


class Sections(unittest.TestCase):
    def test_reads_text_under_headings_without_comments(self):
        found = sections(BODY)
        self.assertEqual(found["Why"], "Part of #36.")
        self.assertEqual(next(iter(found)), "What it now covers")


class Stated(unittest.TestCase):
    def test_drops_the_name_and_the_colon(self):
        self.assertEqual(
            stated(CONTAINS, THEOREM).strip(),
            f"∀ (prog : Program), {F} prog → {V1} prog",
        )

    def test_a_colon_in_a_binder_does_not_end_the_header(self):
        source = f"theorem {CONTAINS} {{p : Program}} (h : {V1} p) :\n  True"
        self.assertEqual(stated(CONTAINS, source).strip(), "True")

    def test_another_declaration_states_nothing(self):
        self.assertEqual(stated(CONTAINS, f"theorem {CONTAINS}' :\n  {V1} p"), "")
        self.assertEqual(stated(CONTAINS, f"def {CONTAINS} : Prop := {V1} p"), "")

    def test_a_name_is_found_only_whole(self):
        self.assertTrue(names_whole(V1, f"({V1} prog)"))
        for other in [f"{V1}0", f"{V1}.contains", f"{V1}'", f"Other.{V1}"]:
            self.assertFalse(names_whole(V1, f"({other} prog)"), other)

    def test_a_name_inside_a_string_or_escaped_identifier_is_not_found(self):
        for other in [
            f'"{V1}"',
            f'"a \\" quote and {V1}"',
            f'"-- {V1}"',
            f"«part of {V1} here»",
        ]:
            statement = stated(CONTAINS, f"theorem {CONTAINS} : {other} = {other}")
            self.assertFalse(names_whole(V1, statement), other)
        statement = stated(CONTAINS, f'theorem {CONTAINS} : "--" = "--" ∧ {V1} p')
        self.assertTrue(names_whole(V1, statement))

    def test_a_name_in_a_comment_is_not_found(self):
        statement = stated(CONTAINS, f"theorem {CONTAINS} : -- {V1}\nTrue")
        self.assertFalse(names_whole(V1, statement))


class Judge(unittest.TestCase):
    def test_a_change_that_loosens_nothing_needs_no_form(self):
        self.assertEqual(judge(BASE, BASE, ""), [])

    def test_a_full_body_passes(self):
        self.assertEqual(judge(BASE, HEAD, BODY), [])

    def test_a_missing_section_fails(self):
        errors = judge(BASE, HEAD, BODY.replace("### Why", "### Reason"))
        self.assertTrue(any("### Why" in e for e in errors), errors)

    def test_an_empty_section_fails(self):
        body = BODY.replace("Part of #36.", "")
        errors = judge(BASE, HEAD, body)
        self.assertTrue(any("### Why" in e for e in errors), errors)

    def test_too_few_examples_fail(self):
        body = BODY.replace(f"{MOJO}\n{MOJO}", "Lists of Bool.", 1)
        errors = judge(BASE, HEAD, body)
        self.assertTrue(any("Newly covered" in e for e in errors), errors)

    def test_no_excluded_example_fails(self):
        body = BODY.replace(
            f"### Still excluded\n\n{MOJO}", "### Still excluded\n\nNone."
        )
        errors = judge(BASE, HEAD, body)
        self.assertTrue(any("Still excluded" in e for e in errors), errors)

    def test_missing_counts_fail(self):
        body = BODY.replace("`ListFunctions`: 120 → `ListFunctions.v1`: 145.", "More.")
        errors = judge(BASE, HEAD, body)
        self.assertTrue(any("count" in e for e in errors), errors)

    def test_an_unpinned_containment_theorem_fails(self):
        base = manifest(**{F: [entry("1", OLD)], V1: [entry("2", WIDER)]})
        head = manifest(
            **{F: [entry("1", OLD), entry("4", ALIAS)], V1: [entry("2", WIDER)]}
        )
        errors = judge(base, head, BODY)
        self.assertTrue(any("land it before" in e for e in errors), errors)

    def test_a_containment_theorem_that_does_not_name_the_version_fails(self):
        for says in [
            "True",
            f"∀ (prog : Program), {F} prog → {V1}0 prog",
            f'"{V1}" = "{V1}"',
        ]:
            theorem = [entry("3", f"theorem {CONTAINS} :\n  {says}")]
            base = manifest(**{**BASE["pinned"], CONTAINS: theorem})
            head = manifest(**{**HEAD["pinned"], CONTAINS: theorem})
            errors = judge(base, head, BODY)
            self.assertTrue(any("land it before" in e for e in errors), (says, errors))

    def test_an_unpinned_version_fails(self):
        base = manifest(**{F: [entry("1", OLD)], CONTAINS: [entry("3", THEOREM)]})
        head = manifest(
            **{F: [entry("1", OLD), entry("4", ALIAS)], CONTAINS: [entry("3", THEOREM)]}
        )
        errors = judge(base, head, BODY)
        self.assertTrue(any("does not pin" in e for e in errors), errors)

    def test_only_grows_must_name_the_theorem(self):
        body = BODY.replace("`ListFunctions.v1.contains`", "the theorem")
        errors = judge(BASE, HEAD, body)
        self.assertTrue(any("does not name" in e for e in errors), errors)

    def test_no_change_in_coverage_needs_no_examples(self):
        base = manifest(**{ALLOWED: [entry("1", "def Allowed := a")]})
        head = manifest(
            **{
                ALLOWED: [
                    entry("1", "def Allowed := a"),
                    entry("2", "def Allowed := a "),
                ]
            }
        )
        body = "\n".join(
            f"### {s}\n\nNo change in coverage: Lean 4.37 hashes differently.\n"
            for s in [
                "What it now covers",
                "Newly covered",
                "Still excluded",
                "Only grows",
                "Conformance programs",
                "Why",
            ]
        )
        self.assertEqual(judge(base, head, body), [])

    def test_removing_a_pin_needs_the_form(self):
        head = manifest(**{F: [entry("1", OLD)], V1: [entry("2", WIDER)]})
        errors = judge(BASE, head, "")
        self.assertTrue(errors)


if __name__ == "__main__":
    unittest.main()
