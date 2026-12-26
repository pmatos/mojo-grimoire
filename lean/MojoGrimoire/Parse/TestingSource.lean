import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Core.Program
import MojoGrimoire.Parse.AssertSource

/-!
The text of the test suites of `std.testing` and of `assert_raises` (#2053),
and of the functions of `std.benchmark` that hold a value back from the
optimizer (#2055), in the language itself.

A program that imports one of these names gets its declaration
(`MojoGrimoire.Parse.withBuildSources`). A `TestSuite` holds the names and the
functions of its tests in order. `run` calls each in turn, keeps the error of
one that fails, and writes a report. The rule is in
`tests/sweep/test-suites/README.md`.

Two things in a report depend on the machine: the path of the file, for which
`?` stands here, as in the error of an assert, and how long each test took. A
test takes a thousand nanoseconds here, so that every time is written `0.001`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The types of `std.testing.suite` that `TestSuite` uses. -/
def suiteParts : List Name := ["TestResult", "TestReport", "TestSuiteReport"]

/-- The names of the forms of `assert_raises` with `error=`, with `check=` and with a type
in brackets, and of the function that makes the one with a type and `check=`. -/
def errorForm : Name := "_assertRaisesError"

@[inherit_doc errorForm]
def checkForm : Name := "_assertRaisesCheck"

@[inherit_doc errorForm]
def typeForm : Name := "_assertRaisesType"

@[inherit_doc errorForm]
def typedCheckForm : Name := "_assertRaisesTypedCheck"

/-- How a test ended: it did not run, it passed or it failed. -/
def testResultSource : String := "
@fieldwise_init
struct TestResult(Equatable, ImplicitlyCopyable, Writable):
    var _value: Int

    def __eq__(self, other: Self) -> Bool:
        return self._value == other._value

    def write_to(self, mut writer: Some[Writer]):
        if self._value == 0:
            writer.write(\"skip\")
        elif self._value == 1:
            writer.write(\"pass\")
        else:
            writer.write(\"fail\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"TestResult.\", self)
"

/-- An expression for the text of a number of nanoseconds, `ns`, as
milliseconds with three digits after the point: whole microseconds, rounded
down, and one instead of none. -/
def milliseconds (ns : String) : String :=
  let micro := s!"({ns} // 1000 + Int({ns} // 1000 == 0))"
  let part (scale : Nat) := s!"{micro} // {scale} % 10"
  s!"{micro} // 1000, \".\", {part 100}, {part 10}, {part 1}"

/-- The report of one test. -/
def testReportSource : String := "
struct TestReport(Copyable, Writable):
    var name: String
    var duration_ns: Int
    var result: TestResult
    var error: Optional[Error]

    def __init__(out self, *, var name: String, duration_ns: Int, result: TestResult, var error: Optional[Error] = None):
        self.name = name^
        self.duration_ns = duration_ns
        self.result = result
        self.error = error^

    @staticmethod
    def passed(*, var name: String, duration_ns: Int) -> Self:
        return Self(name=name^, duration_ns=duration_ns, result=TestResult(1))

    @staticmethod
    def failed(*, var name: String, duration_ns: Int, var error: Error) -> Self:
        return Self(name=name^, duration_ns=duration_ns, result=TestResult(2), error=error^)

    @staticmethod
    def skipped(*, var name: String) -> Self:
        return Self(name=name^, duration_ns=0, result=TestResult(0))

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"    \", self.result, \" [ \", " ++ milliseconds "self.duration_ns" ++ ", \" ] \", self.name)
        if self.error:
            writer.write(\"\\n      \", String(self.error.value()).replace(\"\\n\", \"\\n      \"))

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"TestReport(name='\", self.name, \"', result=TestResult.\", self.result)
        writer.write(\", duration_ns=\", self.duration_ns, \")\")
"

/-- The report of a suite: the reports of its tests, and how many of them
ended in each way. -/
def suiteReportSource : String := "
struct TestSuiteReport(Copyable, Writable):
    var reports: List[TestReport]
    var total_duration_ns: Int
    var passed: Int
    var failures: Int
    var skipped: Int

    def __init__(out self, *, var reports: List[TestReport]):
        self.total_duration_ns = 0
        self.passed = 0
        self.failures = 0
        self.skipped = 0
        for report in reports:
            self.total_duration_ns += report.duration_ns
            if report.result == TestResult(1):
                self.passed += 1
            elif report.result == TestResult(2):
                self.failures += 1
            else:
                self.skipped += 1
        self.reports = reports^

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"\\nRunning \", len(self.reports), \" tests for ? \\n\")
        for report in self.reports:
            writer.write(report, \"\\n\")
        writer.write(\"--------\\nSummary [ \", " ++ milliseconds "self.total_duration_ns" ++ ", \" ] \")
        writer.write(len(self.reports), \" tests run: \", self.passed, \" passed , \")
        writer.write(self.failures, \" failed , \", self.skipped, \" skipped \\n\")
        if self.failures > 0:
            writer.write(\"Test suite' ? 'failed! \\n\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"TestSuiteReport(passed=\", self.passed, \", failed=\", self.failures)
        writer.write(\", skipped=\", self.skipped, \", total_duration_ns=\", self.total_duration_ns, \")\")
"

/-- `TestSuite`, with the methods `more` after its own. A test is a function
with no arguments and no result, which may raise. `test[f]()` of a program
gives the name of `f` as an argument here (`suiteTokens`), and so does
`skip[f]()`. A call of `discover_tests` with its brackets is a method of `more`. The
one here says what a call without them lacks, and stands for a suite that would hold the
function that makes it, for which there is no such suite.

A suite has to be consumed, by `run` or by `abandon`.

Before any test runs, `_chosen` finds which tests are skipped: those that the
program skips, which must be tests of the suite, and those that the arguments
leave out. These are the arguments of the program (`_arguments()`,
`MojoGrimoire.Parse.withBuildSources`), or those that `cli_args` gives. -/
def suiteSource (more : String) : String := "
struct TestSuite(Movable, not Deinitable):
    var _names: List[String]
    var _tests: List[def() raises thin -> None]
    var _skipped: List[String]
    var _args: List[String]

    def __init__(out self, *, var cli_args: Optional[List[StaticString]] = None):
        self._names = []
        self._tests = []
        self._skipped = []
        if cli_args:
            self._args = []
            for arg in cli_args.value():
                self._args.append(String(arg))
        else:
            self._args = _arguments()

    @staticmethod
    def discover_tests[test_funcs: Int](*, var cli_args: Optional[List[StaticString]] = None) raises -> Self:
        comptime assert False
        return Self()

    def test[f: def() raises thin -> None](mut self, name: String):
        self._names.append(name)
        self._tests.append(f)

    def skip[f: def() raises thin -> None](mut self, name: String):
        self._skipped.append(name)

    def _has(self, names: List[String], name: String) -> Bool:
        for other in names:
            if other == name:
                return True
        return False

    def _chosen(self) raises -> List[String]:
        for name in self._skipped:
            if not self._has(self._names, name):
                raise Error(\"trying to skip a test that is not registered in the suite: \", name)
        var skipped = self._skipped.copy()
        if len(self._args) < 2:
            return skipped^
        var flag = self._args[1]
        if flag == \"--skip-all\":
            if len(self._args) > 2:
                raise Error(\"'--skip-all' does not take any arguments\")
            return self._names.copy()
        if flag != \"--only\" and flag != \"--skip\":
            raise Error(\"invalid argument: \", flag, \" (expected '--only' or '--skip')\")
        if len(self._args) == 2:
            raise Error(\"expected test name(s) after '--only' or '--skip'\")
        var given: List[String] = []
        for i in range(2, len(self._args)):
            var name = self._args[i]
            if not self._has(self._names, name):
                var how = \"allowed\" if flag == \"--only\" else \"skipped\"
                raise Error(\"explicitly \", how, \" test not found in suite: \", name)
            given.append(name)
        for name in self._names:
            if self._has(given, name) == (flag == \"--skip\"):
                skipped.append(name)
        return skipped^

    def generate_report(mut self, skip_all: Bool = False) raises -> TestSuiteReport:
        if skip_all:
            for name in self._names:
                self._skipped.append(name)
        var skipped = self._chosen()
        var reports: List[TestReport] = []
        for i in range(len(self._names)):
            if self._has(skipped, self._names[i]):
                reports.append(TestReport.skipped(name=self._names[i]))
                continue
            var error: Optional[Error] = None
            try:
                self._tests[i]()
            except e:
                error = e^
            if error:
                reports.append(TestReport.failed(name=self._names[i], duration_ns=1000, error=error.value()))
            else:
                reports.append(TestReport.passed(name=self._names[i], duration_ns=1000))
        return TestSuiteReport(reports=reports^)

    def run(deinit self, *, quiet: Bool = False, skip_all: Bool = False) raises:
        var report = self.generate_report(skip_all)
        if report.failures > 0:
            raise Error(String(report))
        if not quiet:
            print(report)

    def abandon(deinit self):
        pass
" ++ more

/-- The parameters of a form of `assert_raises` for its place: that of the call, and with
`located` also the one that `location=` gives. -/
def placeParameters (located : Bool) : String :=
  (if located then "location: Optional[SourceLocation] = None, " else "") ++ "_call_place: StaticString = \"\""

/-- An expression for the text of the place of a block that raises nothing. -/
def raisedPlace (located : Bool) : String :=
  let own := "String(\"?\", \".mojo:\" if _call_place else \"\", _call_place)"
  if located then spotText own else own

/-- One of the forms of `assert_raises`: the struct `name` with the parameters `params`,
whose field `field` of the type `type` is given by the keyword `key`, if any. An error
that is raised under it ends there if it has the type `X` and `fits` holds. -/
def assertRaisesForm (located : Bool) (name params field type key fits : String) : String := "
struct " ++ name ++ "[" ++ params ++ "](Movable):
    var " ++ field ++ ": " ++ type ++ "
    var _place: String

    def __init__(out self, *, var " ++ key ++ ": " ++ type ++ ", " ++ placeParameters located ++ "):
        self." ++ field ++ " = " ++ key ++ "^
        self._place = " ++ raisedPlace located ++ "

    def __enter__(self):
        pass

    def __exit__(self) raises:
        raise Error(String(\"AssertionError: Didn't raise at \", self._place))

    def __exit__[Raised: AnyType](self, error: Raised) -> Bool:
        comptime if Raised == Self.X:
            return " ++ fits ++ "
        else:
            return False
"

/-- `assert_raises`: the block under it must raise an error whose text holds `contains`
when that is given. Another error goes on. With a type in brackets the error has to be of
that type, with `error=` equal to that one, and with `check=` the function has to hold for
it: a call with one of these is a call of `typeForm`, `errorForm`,
`checkForm` or `typedCheckForm` (`suiteTokens`). Each takes a place too when `located` holds. -/
def assertRaisesSource (located : Bool) : String := "
struct assert_raises:
    var _part: String
    var _place: String

    def __init__(out self, *, " ++ placeParameters located ++ "):
        self._part = \"\"
        self._place = " ++ raisedPlace located ++ "

    def __init__(out self, *, contains: String, " ++ placeParameters located ++ "):
        self._part = contains
        self._place = " ++ raisedPlace located ++ "

    def __enter__(self):
        pass

    def __exit__(self) raises:
        raise Error(String(\"AssertionError: Didn't raise at \", self._place))

    def __exit__(self, error: Error) -> Bool:
        return Bool(String(error).find(self._part))

struct " ++ typeForm ++ "[X: AnyType]:
    var _place: String

    def __init__(out self, *, " ++ placeParameters located ++ "):
        self._place = " ++ raisedPlace located ++ "

    def __enter__(self):
        pass

    def __exit__(self) raises:
        raise Error(String(\"AssertionError: Didn't raise at \", self._place))

    def __exit__[Raised: AnyType](self, error: Raised) -> Bool:
        return Raised == Self.X

def " ++ typedCheckForm ++ "[X: AnyType, F: def(X) -> Bool](*, var check: F, " ++ placeParameters located ++ ") -> " ++ checkForm ++ "[X, F]:
    return " ++ checkForm ++ "[X, F](check=check^, " ++ (if located then "location=location, " else "") ++ "_call_place=_call_place)
" ++ assertRaisesForm located errorForm "X: Equatable & Deinitable & Movable" "_error" "Self.X" "error"
      "rebind[Self.X](error) == self._error" ++
  assertRaisesForm located checkForm "X: AnyType, F: def(X) -> Bool" "_check" "Self.F" "check"
      "self._check(rebind[Self.X](error))"

/-- `keep`, `black_box` or `clobber_memory`, which do nothing that a program
can see. The first two are instructions of the machine, so compile-time code has
none of them. -/
def heldBackSource : Name → String
  | "keep" => s!"
def {heldInstruction "keep"}():
    pass

def keep[T: AnyType, //](value: T):
    {heldInstruction "keep"}()
"
  | "black_box" => s!"
def {heldInstruction "black_box"}():
    pass

def black_box[T: AnyType, //](ref value: T) -> ref[value] T:
    {heldInstruction "black_box"}()
    return value

def black_box[T: Movable, //](*, var take: T) -> T:
    {heldInstruction "black_box"}()
    return take^
"
  | _ => "
def clobber_memory():
    pass
"

end MojoGrimoire.Parse
