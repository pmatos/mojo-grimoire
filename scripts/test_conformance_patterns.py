"""Tests of the patterns of tests/conformance/diagnostics.json, which map
the compiler's first error to a class of the model's: how the first error
is read, that every recorded rejection classifies as recorded, how the
patterns are anchored, that a name holding a `'` still reaches its
anchored entry (#351), and that every class names one of the model and
has a mutation of a generated program that reaches it (#503). Run under
scripts/test_conformance.py, whose hook runs them."""

import json
import os
import re
import unittest

from conformance import SUITE, load_patterns, name_of, programs
from conformance_compiler import classify, failed_output, first_error


class Diagnostics(unittest.TestCase):
    def test_first_error_drops_the_location(self):
        stderr = "/x/a.mojo:3:5: error: use of uninitialized value 'a'\nnote: here\n"
        self.assertEqual(first_error(stderr), "use of uninitialized value 'a'")

    def test_failed_instantiation_names_its_constraint(self):
        stderr = (
            "/x/a.mojo:1:5: error: function instantiation failed\n"
            "/x/a.mojo:3:13: note: call expansion failed\n"
            "list.mojo:9:9: note: constraint failed: negative indexing is not supported\n"
            "mojo: error: failed to run the pass manager\n"
        )
        self.assertEqual(
            first_error(stderr),
            "function instantiation failed: "
            "constraint failed: negative indexing is not supported",
        )

    def test_a_constraint_after_the_next_error_is_not_taken(self):
        stderr = (
            "a.mojo:1:5: error: function instantiation failed\n"
            "a.mojo:2:5: error: other\n"
            "note: constraint failed: unrelated\n"
        )
        self.assertEqual(first_error(stderr), "function instantiation failed")

    def test_an_assertion_is_not_printed_output(self):
        stdout = "before\nAt: /x/a.mojo:5:13: Assert Error: index -1 is out of bounds\n"
        self.assertEqual(
            failed_output(stdout), (("before",), "index -1 is out of bounds")
        )
        self.assertEqual(failed_output("a\nb\n"), (("a", "b"), None))

    def test_classify_takes_the_first_match(self):
        patterns = [("uninit", "uninitializedUse"), ("value", "other")]
        self.assertEqual(
            classify("use of uninitialized value", patterns), "uninitializedUse"
        )
        self.assertIsNone(classify("something else", patterns))

    def test_the_suite_patterns_load_and_name_known_classes(self):
        lean = (
            SUITE.parent.parent / "lean" / "MojoGrimoire" / "Driver" / "Main.lean"
        ).read_text()
        for _, cls in load_patterns():
            self.assertIn(f'=> "{cls}"', lean)

    def test_every_class_has_a_mutation_that_reaches_it(self):
        # The Lean build checks that each mutation is rejected with its
        # class; this checks that every class of the patterns has one.
        lean = (
            SUITE.parent.parent / "lean" / "MojoGrimoireGen" / "Reject.lean"
        ).read_text()
        for _, cls in load_patterns():
            self.assertIn(f'("{cls}", fun p', lean)


class NamesHoldingAQuote(unittest.TestCase):
    """A name may itself hold a `'`, as a backtick identifier or a string
    parameter such as Tag["it's immutable"] does, and its anchored entry
    still takes it (#351)."""

    def test_uninitialized_use(self):
        message = "use of uninitialized value 'it's immutable'"
        self.assertEqual(classify(message, load_patterns()), "uninitializedUse")

    def test_implicit_copy(self):
        message = (
            "value of type 'Tag[\"it's immutable\"]' cannot be implicitly "
            "copied, it does not conform to 'ImplicitlyCopyable'"
        )
        self.assertEqual(classify(message, load_patterns()), "implicitCopy")

    def test_unknown_declaration(self):
        message = "use of unknown declaration 'it's immutable'"
        self.assertEqual(classify(message, load_patterns()), "unknownVariable")

    def test_the_loose_pattern_does_not_take_a_bare_immutable(self):
        # The keyword-argument message keeps no class until the model reads
        # keyword arguments (#352), rather than the callee's name's class.
        message = (
            "invalid call to 'immutable': unexpected keyword argument 'uninitialized'"
        )
        self.assertIsNone(classify(message, load_patterns()))


class Suite(unittest.TestCase):
    def test_names(self):
        progs = programs()
        self.assertTrue(progs)
        self.assertTrue(all(not os.path.isabs(name_of(p)) for p in progs))
        self.assertIn("basics/arithmetic", {name_of(p) for p in progs})

    def test_every_recorded_rejection_classifies_as_recorded(self):
        patterns, seen, wrong = load_patterns(), 0, []
        for name, recorded in recorded_rejections():
            seen += 1
            got = classify(recorded["diagnostic"], patterns)
            if got != recorded["class"]:
                wrong.append(f"{name}: {recorded['class']} -> {got}")
        self.assertTrue(seen)
        self.assertEqual(wrong, [], "re-record the programs a pattern reclassifies")

    def test_no_loose_pattern_can_take_a_quoted_name(self):
        patterns = [pattern for pattern, _ in load_patterns()]
        quoting = [p for p in patterns if holds_a_name(p)]
        first_loose = next(
            (i for i, p in enumerate(patterns) if not whole(p)), len(patterns)
        )
        wrong = [f"{p} is not anchored" for p in quoting if not whole(p)]
        wrong += [
            f"{p} below a loose pattern" for p in patterns[first_loose:] if p in quoting
        ]
        for name, recorded in recorded_rejections():
            message = recorded["diagnostic"]
            first = classify(message, [(p, p) for p in patterns])
            if "'" in message and first not in quoting:
                wrong.append(f"{name}: no pattern with a name slot for {message}")
        self.assertEqual(wrong, [])

    def test_name_slots_and_anchors(self):
        for slot in ["'[^']*'", "'[^']+'", "'\\w+'", "'.*'", "'.+'", "because .* is"]:
            self.assertTrue(holds_a_name(f"^value {slot} used$"), slot)
        self.assertFalse(holds_a_name("^expected \\d+ elements, found \\.$"))
        self.assertTrue(whole("^a (b|c) [|]\\|$"))
        for loose in ["^zzz|immutable$", "a$", "^a", "^a\\$"]:
            self.assertFalse(whole(loose), loose)


def recorded_rejections():
    """Each recorded rejection of the suite, with its program's name."""
    for program in programs():
        path = program.with_suffix(".json")
        if path.exists():
            recorded = json.loads(path.read_text())
            if recorded["outcome"] == "rejected":
                yield name_of(program), recorded


def holds_a_name(pattern: str) -> bool:
    """Whether a pattern has a wildcard that can match a quoted name."""
    return NAME_SLOT.search(pattern) is not None


NAME_SLOT = re.compile(r"'(\[\^'\]|\\[wS]|\.)[*+]\??'|(?<!\\)\.[*+]")


def whole(pattern: str) -> bool:
    """Whether a pattern is one ^...$, with no | outside a group or a class."""
    depth, escaped, literal, in_class = 0, False, False, False
    for c in pattern:
        literal, escaped = escaped, c == "\\" and not escaped
        if literal or escaped:
            continue
        if in_class:
            in_class = c != "]"
        elif c == "[":
            in_class = True
        elif c in "()":
            depth += 1 if c == "(" else -1
        elif c == "|" and depth == 0:
            return False
    return pattern.startswith("^") and pattern.endswith("$") and not literal


if __name__ == "__main__":
    unittest.main()
