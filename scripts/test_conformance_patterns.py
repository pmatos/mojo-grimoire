"""Tests of the patterns of tests/conformance/diagnostics.json, which map
the compiler's first error to a class of the model's: how the first error
is read, that every recorded rejection classifies as recorded, how the
patterns are anchored, that a name holding a `'` still reaches its
anchored entry (#351), that a quoted word a pattern spells out needs no
name slot (#844), that every recorded rejection of the sweep still
classifies as recorded (#868), and that every class names one of the
model and has exactly one mutation of a generated program that reaches
it, as many as the Lean test counts (#503, #868). Run under
scripts/test_conformance.py, whose hook runs them."""

import json
import os
import re
import subprocess
import unittest
from pathlib import Path
from unittest import mock

from conformance import ROOT, SUITE, load_patterns, name_of, programs
from conformance_compiler import classify, failed_output, first_error, run_compiler
from sweep import SWEEP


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

    def test_range_numeric_constraint_at_both_optimization_levels(self):
        patterns = load_patterns()
        message = "function instantiation failed: constraint failed: "
        for note in (
            "range requires a numeric dtype",
            "the SIMD type must be numeric",
            # The message of a program's own `comptime assert` (#1814).
            "it's false",
        ):
            with self.subTest(note=note):
                diagnostic = message + note
                self.assertEqual(classify(diagnostic, patterns), "violatedConstraint")
                self.assertIsNone(classify("other " + diagnostic, patterns))

    def test_range_index_literal(self):
        patterns = load_patterns()
        prefix = "invalid call to '__getitem__': value passed to 'idx' cannot be "
        message = prefix + "converted from slice literal to 'I'"
        suffix = ", argument type '{}' does not conform to trait 'Indexer'"
        for extra in ("", suffix.format("Slice"), suffix.format("ContiguousSlice")):
            with self.subTest(extra=extra):
                diagnostic = message + extra
                self.assertEqual(classify(diagnostic, patterns), "typeMismatch")
                self.assertIsNone(classify("other " + diagnostic, patterns))
                self.assertIsNone(classify(diagnostic + " here", patterns))
        self.assertIsNone(classify(message + suffix.format("List"), patterns))
        wrong_trait = suffix.format("Slice").replace("Indexer", "Intable")
        self.assertIsNone(classify(message + wrong_trait, patterns))
        self.assertEqual(
            classify(prefix + "converted from list literal to 'I'", patterns),
            "typeMismatch",
        )
        self.assertIsNone(
            classify(prefix + "converted from tuple literal to 'I'", patterns)
        )

    def test_a_constraint_after_the_next_error_is_not_taken(self):
        stderr = (
            "a.mojo:1:5: error: function instantiation failed\n"
            "a.mojo:2:5: error: other\n"
            "note: constraint failed: unrelated\n"
        )
        self.assertEqual(first_error(stderr), "function instantiation failed")

    def test_failed_instantiation_needs_its_own_rebind_note(self):
        message = "function instantiation failed"
        reason = "rebind input type 'A' does not match result type 'B'"
        error = f"a.mojo:1:5: error: {message}\n"
        note = f"a.mojo:2:5: note: error: {reason}\n"
        patterns = load_patterns()
        self.assertEqual(first_error(error + note), f"{message}: {reason}")
        self.assertEqual(classify(first_error(error + note), patterns), "typeMismatch")
        self.assertIsNone(classify(message, patterns))
        self.assertEqual(first_error(error + "error: other\n" + note), message)

    def test_an_assertion_is_not_printed_output(self):
        stdout = "before\nAt: /x/a.mojo:5:13: Assert Error: index -1 is out of bounds\n"
        self.assertEqual(
            failed_output(stdout, Path("/x/a.mojo")),
            (("before",), "index -1 is out of bounds"),
        )
        self.assertEqual(failed_output("a\nb\n", Path("/x/a.mojo")), (("a", "b"), None))

    def test_classify_takes_the_first_match(self):
        patterns = [("uninit", "uninitializedUse"), ("value", "other")]
        self.assertEqual(
            classify("use of uninitialized value", patterns), "uninitializedUse"
        )
        self.assertIsNone(classify("something else", patterns))

    def test_the_suite_patterns_load_and_name_known_classes(self):
        lean = (ROOT / "lean" / "MojoGrimoire" / "Driver" / "Main.lean").read_text()
        for _, cls in load_patterns():
            self.assertIn(f'=> "{cls}"', lean)

    def test_every_class_has_one_mutation_that_reaches_it(self):
        # The Lean build checks that each mutation is rejected with its
        # class; this checks that the classes of the mutations are those of
        # the patterns, each once.
        gen = ROOT / "lean" / "MojoGrimoireGen"
        files = [gen / "Changes.lean", *sorted(gen.glob("Reject*.lean"))]
        found = [cls for file in files for cls in MUTATION.findall(file.read_text())]
        self.assertCountEqual(found, pattern_classes())

    def test_the_lean_test_counts_every_class(self):
        # The Lean test's count of the mutations is a literal, which a merge
        # of two PRs that each add a class can leave one short (#868).
        lean = (ROOT / "lean" / "MojoGrimoireTest" / "Gen" / "Reject.lean").read_text()
        counts = MUTATION_COUNT.findall(lean)
        self.assertIn("Reject.allMutations.length", [guard for guard, _ in counts])
        for guard, count in counts:
            self.assertEqual(int(count), len(pattern_classes()), guard)


class EmptyOptional(unittest.TestCase):
    program = Path("/tmp/space: copy/source [a]+(1).mojo")
    reason = (
        "`Optional.value()` called on empty `Optional`. Consider using `if optional:` "
        "to check whether the `Optional` is empty before calling `.value()`, "
        "or use `.or_else()` to provide a default value."
    )
    line = f"ABORT: {program}:4:22: {reason}"

    def observe(self, stdout, code=-4, program=program):
        build = subprocess.CompletedProcess([], 0, "", "")
        run = subprocess.CompletedProcess(
            [], code, stdout.encode(), b"runtime detail\n"
        )
        with mock.patch(
            "conformance_compiler.subprocess.run", side_effect=[build, run]
        ):
            return run_compiler(program, "mojo", [])

    def test_only_the_last_line_is_the_reason(self):
        for prior in ((), ("before", self.line, "", "At: /x:5:13: Assert Error: text")):
            with self.subTest(prior=prior):
                result = self.observe("\n".join((*prior, self.line)) + "\n")
                self.assertEqual((result.outcome, result.exit_code), ("failed", -4))
                self.assertEqual(result.stdout, prior)
                self.assertEqual(result.detail, self.reason)

    def test_relative_source_matches_its_absolute_location(self):
        program = Path("nested/../source.mojo")
        line = f"ABORT: {program.absolute()}:13:1: {self.reason}"
        result = self.observe(line, program=program)
        self.assertEqual((result.stdout, result.detail), ((), self.reason))

    def test_cached_location_can_name_an_earlier_copy_of_the_source(self):
        earlier = self.line.replace(str(self.program.parent), "/earlier checkout")
        result = self.observe("before\n" + earlier + "\n")
        self.assertEqual((result.stdout, result.detail), (("before",), self.reason))

    def test_successful_output_is_unchanged(self):
        result = self.observe(self.line + "\n", code=0)
        self.assertEqual((result.outcome, result.exit_code), ("finished", 0))
        self.assertEqual(result.stdout, (self.line,))
        self.assertIsNone(result.detail)

    def test_similar_text_is_ordinary_output(self):
        cases = [
            self.line + "\n\n",
            "before " + self.line,
            self.line + "!",
            self.line[:-1],
            self.line.replace("ABORT:", "ERROR:"),
            self.line.replace("empty", "another"),
            self.line.replace(self.program.name, "other.mojo"),
            self.line.replace(self.program.name, "other-" + self.program.name),
            self.line.replace(str(self.program), self.program.name),
            self.line.replace(str(self.program), "relative/" + self.program.name),
            self.line.replace(str(self.program), "/bad\0/" + self.program.name),
            self.line.replace("[a]+(1)", "aa1"),
        ]
        for location in ("0:1", "2:0", "-1:2", "1:03", "4", "2:３", "1:2:3"):
            cases.append(self.line.replace("4:22", location))
        for text in cases:
            with self.subTest(text=text):
                self.assertEqual(
                    failed_output(text, self.program), (tuple(text.splitlines()), None)
                )

    def test_a_failure_after_printed_text_uses_stderr(self):
        result = self.observe(self.line + "\nafter")
        self.assertEqual(result.stdout, (self.line, "after"))
        self.assertEqual(result.detail, "runtime detail")

    def test_a_later_assertion_remains_the_reason(self):
        result = self.observe(self.line + "\nAt: /x:5:13: Assert Error: failed\n")
        self.assertEqual(result.stdout, (self.line,))
        self.assertEqual(result.detail, "failed")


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
        # The keyword-argument message has its own class (#1740), whatever
        # the callee's name.
        message = (
            "invalid call to 'immutable': unexpected keyword argument 'uninitialized'"
        )
        self.assertEqual(classify(message, load_patterns()), "unexpectedKeyword")


class Suite(unittest.TestCase):
    def test_names(self):
        progs = programs()
        self.assertTrue(progs)
        self.assertTrue(all(not os.path.isabs(name_of(p)) for p in progs))
        self.assertIn("basics/arithmetic", {name_of(p) for p in progs})

    def test_every_recorded_rejection_classifies_as_recorded(self):
        # The sweep's records too, since a record that keeps a class of
        # `null` agrees with any rejection in scripts/sweep.py (#868).
        suite = list(recorded_rejections())
        sweep = [(f"sweep/{n}", r) for n, r in recorded_rejections(SWEEP)]
        self.assertTrue(suite)
        self.assertTrue(sweep)
        patterns, wrong = load_patterns(), []
        for name, recorded in suite + sweep:
            got = classify(recorded["diagnostic"], patterns)
            if got != recorded["class"]:
                wrong.append(f"{name}: {recorded['class']} -> {got}")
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
            if (
                "'" in message
                and first not in quoting
                and not quotes_spelled_out(first, message)
            ):
                wrong.append(f"{name}: no pattern with a name slot for {message}")
        self.assertEqual(wrong, [])

    def test_name_slots_and_anchors(self):
        for slot in ["'[^']*'", "'[^']+'", "'\\w+'", "'.*'", "'.+'", "because .* is"]:
            self.assertTrue(holds_a_name(f"^value {slot} used$"), slot)
        self.assertFalse(holds_a_name("^expected \\d+ elements, found \\.$"))
        self.assertTrue(whole("^a (b|c) [|]\\|$"))
        for loose in ["^zzz|immutable$", "a$", "^a", "^a\\$"]:
            self.assertFalse(whole(loose), loose)


class QuotesSpelledOut(unittest.TestCase):
    """A quoted part of a message that the pattern writes out, a word or a
    group of words between quotes, holds no name of the program's (#844)."""

    NO_MAIN = "^module does not contain a 'main' function$"
    NOT_IN_LOOP = "^'(break|continue)' is not inside a loop$"

    def test_a_word_between_quotes(self):
        message = "module does not contain a 'main' function"
        self.assertTrue(quotes_spelled_out(self.NO_MAIN, message))

    def test_a_group_of_words_between_quotes(self):
        for word in ["break", "continue"]:
            message = f"'{word}' is not inside a loop"
            self.assertTrue(quotes_spelled_out(self.NOT_IN_LOOP, message), word)

    def test_no_pattern_or_a_loose_one(self):
        self.assertFalse(quotes_spelled_out(None, "use of 'x'"))
        self.assertFalse(quotes_spelled_out("uninitialized", "uninitialized 'x'"))
        loose = "a 'main' function$"
        self.assertFalse(quotes_spelled_out(loose, "x 'y' a 'main' function"))
        self.assertFalse(quotes_spelled_out(loose, "a 'main' function"))

    def test_a_wildcard_between_quotes(self):
        for part in ["'ma.n'", "'[a-z]+'", "'(a|.*)'", "'(a|b)+'", "'\\w+'"]:
            pattern = f"^value {part} used$"
            self.assertFalse(quotes_spelled_out(pattern, "value 'main' used"), part)

    def test_a_quantified_quote(self):
        self.assertFalse(quotes_spelled_out("^value 'a'?$", "value 'a"))

    def test_a_quote_the_pattern_does_not_write_out(self):
        pattern = "^'main' takes [a-z']+$"
        self.assertFalse(quotes_spelled_out(pattern, "'main' takes 'x'"))
        pattern = "^value [a-z']+ is 'main'$"
        self.assertFalse(quotes_spelled_out(pattern, "value 'x' is 'main'"))

    def test_a_quote_inside_a_class_is_not_a_bound(self):
        pattern = "^value [']main[']$"
        self.assertFalse(quotes_spelled_out(pattern, "value 'main'"))
        for pattern in ["^[]'a''b']$", "^[^]'a''b']$"]:
            self.assertFalse(quotes_spelled_out(pattern, "'"), pattern)

    def test_a_pattern_whose_groups_are_referred_to(self):
        for pattern in ["^'main' (\\w+) \\1$", "^(?P<q0>a) 'main'$"]:
            message = "'main' ab ab" if "1" in pattern else "a 'main'"
            self.assertFalse(quotes_spelled_out(pattern, message), pattern)


def recorded_rejections(root=SUITE):
    """Each recorded rejection under `root`, the suite unless another is
    given, with its program's name."""
    for program in programs(root):
        path = program.with_suffix(".json")
        if path.exists():
            recorded = json.loads(path.read_text())
            if recorded["outcome"] == "rejected":
                yield name_of(program, root), recorded


def pattern_classes() -> set[str]:
    """The classes that the patterns of diagnostics.json name."""
    return {cls for _, cls in load_patterns()}


MUTATION = re.compile(r'\("(\w+)",\s*fun p\b')

MUTATION_COUNT = re.compile(
    r"^#guard (.*Reject\.allMutations\b.*) == (\d+)$", re.MULTILINE
)


def holds_a_name(pattern: str) -> bool:
    """Whether a pattern has a wildcard that can match a quoted name."""
    return NAME_SLOT.search(pattern) is not None


NAME_SLOT = re.compile(r"'(\[\^'\]|\\[wS]|\.)[*+]\??'|(?<!\\)\.[*+]")


def quotes_spelled_out(pattern: str | None, message: str) -> bool:
    """Whether a whole pattern writes out every quoted part of a message it
    matches: each `'` of the message bounds a part matched by a quote, a
    word or a group of `|`-separated words, and a quote of the pattern, such
    as `'main'` or `'(break|continue)'`, which no name can fill (#844)."""
    if pattern is None or not whole(pattern) or REFERENCE.search(pattern):
        return False
    quotes = quotes_of(pattern)
    if len(quotes) % 2:
        return False
    marked, parts = pattern, 0
    for start, end in reversed(list(zip(quotes[::2], quotes[1::2]))):
        quantified = pattern[end + 1 : end + 2] in ("*", "+", "?", "{")
        if SPELLED_OUT.fullmatch(pattern[start + 1 : end]) and not quantified:
            group = f"(?P<q{parts}>{marked[start : end + 1]})"
            marked, parts = marked[:start] + group + marked[end + 1 :], parts + 1
    match = re.search(marked, message)
    if match is None:
        return False
    bounds = set()
    for part in range(parts):
        start, end = match.span(f"q{part}")
        if start >= 0:
            bounds |= {start, end - 1}
    return all(i in bounds for i, c in enumerate(message) if c == "'")


SPELLED_OUT = re.compile(r"\w+|\(\w+(\|\w+)+\)")

# A backreference, a named group or a conditional, whose numbers or names the
# groups that quotes_spelled_out adds would change, or a class that opens with
# a `]`, which bare() reads as closing.
REFERENCE = re.compile(r"\\\d|\(\?P|\(\?\(|\[\^?\]")


def bare(pattern: str):
    """Each character of a pattern, with its index, that is neither escaped,
    nor an escape, nor in a class or its brackets. A `]` first in a class
    ends it here, as whole() has always read it."""
    escaped, in_class = False, False
    for i, c in enumerate(pattern):
        if escaped:
            escaped = False
        elif c == "\\":
            escaped = True
        elif in_class:
            in_class = c != "]"
        elif c == "[":
            in_class = True
        else:
            yield i, c


def quotes_of(pattern: str) -> list[int]:
    """Where a pattern has a `'` that is neither escaped nor in a class."""
    return [i for i, c in bare(pattern) if c == "'"]


def whole(pattern: str) -> bool:
    """Whether a pattern is one ^...$, with no | outside a group or a class."""
    depth, last = 0, None
    for i, c in bare(pattern):
        last = i
        if c in "()":
            depth += 1 if c == "(" else -1
        elif c == "|" and depth == 0:
            return False
    return (
        pattern.startswith("^") and last == len(pattern) - 1 and pattern.endswith("$")
    )


if __name__ == "__main__":
    unittest.main()
