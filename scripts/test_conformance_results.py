"""What scripts/conformance.py reads from the model's output, and how it
compares two results."""

import unittest

from conformance import compare, model_result, runs_cleanly
from conformance_compiler import Result


class ModelOutput(unittest.TestCase):
    def test_finished(self):
        r = model_result(0, "a 1\nb\n", "")
        self.assertEqual(r, Result("finished", ("a 1", "b")))

    def test_rejected(self):
        r = model_result(1, "", "rejected: implicitCopy in main\n")
        self.assertEqual((r.outcome, r.error_class), ("rejected", "implicitCopy"))

    def test_rejected_without_location(self):
        r = model_result(1, "", "rejected: duplicate in \n")
        self.assertEqual((r.outcome, r.error_class), ("rejected", "duplicate"))
        self.assertIsNone(r.detail)

    def test_rejected_in_a_type_with_parameters(self):
        err = "rejected: violatedConstraint in Tuple[Int, List[W]].write_to\n"
        r = model_result(1, "", err)
        self.assertEqual((r.outcome, r.error_class), ("rejected", "violatedConstraint"))

    def test_failed_keeps_output(self):
        r = model_result(2, "before\n", "run-time error: divisionByZero\n")
        self.assertEqual(r.outcome, "failed")
        self.assertEqual(r.stdout, ("before",))
        self.assertEqual(r.detail, "divisionByZero")

    def test_syntax_error_is_an_error(self):
        r = model_result(3, "", "syntax error: line 2: expected a name\n")
        self.assertEqual(r.outcome, "error")
        self.assertIn("line 2", r.detail)


class Compare(unittest.TestCase):
    def test_agreement(self):
        r = Result("finished", ("1",))
        self.assertEqual(compare(r, r), [])

    def test_outcome_differs(self):
        found = compare(Result("finished", ()), Result("rejected", (), "x"))
        self.assertEqual(len(found), 1)
        self.assertIn("outcome", found[0])

    def test_output_differs(self):
        found = compare(Result("finished", ("1",)), Result("finished", ("2",)))
        self.assertIn("output", found[0])

    def test_rejection_class(self):
        exp = Result("rejected", (), "implicitCopy")
        self.assertEqual(compare(exp, Result("rejected", (), "implicitCopy")), [])
        self.assertIn("class", compare(exp, Result("rejected", (), "typeMismatch"))[0])
        unclassified = Result("rejected", (), None)
        self.assertIn("no class", compare(unclassified, exp)[0])

    def test_failure_compares_output_not_class(self):
        exp = Result("failed", ("before",), None, "abort")
        act = Result("failed", ("before",), None, "indexOutOfBounds")
        self.assertEqual(compare(exp, act), [])

    def test_stuck_is_never_agreement(self):
        exp = Result("failed", ())
        act = Result("failed", (), None, "stuck (no value)")
        self.assertIn("stuck", compare(exp, act)[0])
        self.assertIn("stuck", runs_cleanly(act)[0])

    def test_error_is_never_agreement(self):
        act = Result("error", (), None, "syntax error")
        self.assertIn("could not run", compare(Result("finished", ()), act)[0])


if __name__ == "__main__":
    unittest.main()
