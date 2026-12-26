import MojoGrimoire.Driver.Main

/-!
Tests of the test suites of `std.testing`, of `assert_raises` (#2053) and of
`keep` and `black_box` (#2055). The rule is checked by the probes of
`tests/sweep/test-suites/` and `tests/sweep/hold-back/`; this is one test of
each part of it, and of what those probes take out of a report: the place and
the times. Each verdict but those outside the subset is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Suites

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, run with the arguments `args`, or the
class of its error. -/
private def result (source : String) (args : List String := []) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error e.message
  | .error (.outside o) => .error o.message
  | .ok prog => match (runIn prog { arguments := "program" :: args } 100000).1 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) (args : List String := []) : Bool :=
  (result source args).toOption == some out

private def fails (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

-- The report of a suite with a test of each kind.
#guard prints "from std.testing import TestSuite
def test_b() raises:
    print(\"b\")
def helper(n: Int) -> Int:
    return n
def test_a() raises:
    raise Error(\"x\\ny\")
def test_c() raises:
    print(\"c\")
def main() raises:
    var s = TestSuite.discover_tests[__functions_in_module()]()
    s.skip[test_c]()
    try:
        s^.run()
    except e:
        print(e)
" ["b", "", "Running 3 tests for ? ", "    pass [ 0.001 ] test_b", "    fail [ 0.001 ] test_a", "      x", "      y",
  "    skip [ 0.001 ] test_c", "--------", "Summary [ 0.002 ] 3 tests run: 1 passed , 1 failed , 1 skipped ",
  "Test suite' ? 'failed! ", ""]

-- One test that does not raise stops the suite.
#guard prints "from std.testing import TestSuite
def test_a() raises:
    print(\"a\")
def test_b():
    print(\"b\")
comptime tests = __functions_in_module()
def main():
    try:
        TestSuite.discover_tests[tests]().run()
    except e:
        print(e)
" ["test function 'test_b' has nonconforming signature"]

-- A test that finds the tests is itself among them, which has no end.
#guard fails "from std.testing import TestSuite
def test_a() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
def main() raises:
    test_a()
" "violatedConstraint"

-- An error without the text goes on, and a block without an error raises one.
#guard prints "from std.testing import assert_raises
def main():
    try:
        with assert_raises(contains=\"a\"):
            raise Error(\"cat\")
        print(\"next\")
        with assert_raises(contains=\"b\"):
            raise Error(\"cat\")
    except e:
        print(e)
    try:
        with assert_raises():
            print(\"body\")
    except e:
        print(e)
" ["next", "cat", "body", "AssertionError: Didn't raise at ?.mojo:12:27"]

-- An assert that is given a place has that one in its error.
#guard prints "from std.testing import assert_equal, assert_raises
from std.reflection import SourceLocation
def main():
    try:
        assert_equal(1, 2, location=SourceLocation(3, 4, \"a.txt\"))
    except e:
        print(e)
    try:
        with assert_raises(location=SourceLocation(5, 6, \"\")):
            pass
    except e:
        print(e)
" ["At a.txt:3:4: AssertionError: `left == right` comparison failed:", "   left: 1", "  right: 2",
   "AssertionError: Didn't raise at :5:6"]

-- The arguments of the program choose among the tests.
private def chosen : String := "from std.testing import TestSuite
def test_a() raises:
    print(\"a\")
def test_b() raises:
    print(\"b\")
def main():
    try:
        TestSuite.discover_tests[(test_a, test_b)]().run(quiet=True)
    except e:
        print(e)
"

#guard prints chosen ["a", "b"]
#guard prints chosen ["b"] ["--only", "test_b"]
#guard prints chosen ["b"] ["--skip", "test_a"]
#guard prints chosen [] ["--skip-all"]
#guard prints chosen ["explicitly allowed test not found in suite: b"] ["--only", "b"]

#guard prints "from std.benchmark import keep, black_box
def main():
    var xs: List[Int] = [1, 2]
    keep(xs)
    black_box(xs).append(3)
    print(xs, black_box(take=4))
" ["[1, 2, 3] 4"]

end MojoGrimoireTest.Comptime.Suites
