import MojoGrimoire.Core.Library

/-!
The names of the library that help to test and to measure a program
(#2053, #2055).
-/

namespace MojoGrimoire.Core

/-- The names of `std.testing` for test suites (#2053), which a text of the
library declares (`MojoGrimoire.Parse.helperSources`). -/
def suiteNames : List Name := ["TestSuite", "TestResult", "TestReport", "TestSuiteReport"]

/-- The names of `std.benchmark` that hold a value back from the optimizer
(#2055), which a text of the library declares too. -/
def heldBackFunctions : List Name := ["keep", "black_box", "clobber_memory"]

/-- The function that the text of `x`, one of these, calls for its instruction of the
machine, which compile-time code cannot run (`MojoGrimoire.Comptime.needsProcessor`). -/
def heldInstruction (x : Name) : Name := "_instruction_of_" ++ x

/-- The names of `std.benchmark.benchmark` (#2055): `run`, and what its report
is made of. -/
def measuringNames : List Name := ["run", "Report", "Unit", "Batch"]

/-- The names of `std.benchmark.bencher` (#2055): `Bench` and its settings. -/
def benchNames : List Name :=
  ["Bench", "BenchConfig", "BenchId", "Bencher", "BenchMetric", "BenchmarkInfo", "Format", "Mode", "ThroughputMeasure"]

/-- The names of `std.benchmark` that measure functions, which a text of the
library declares (`MojoGrimoire.Parse.benchmarkSources`). -/
def benchmarkNames : List Name := measuringNames ++ benchNames

/-- Every name that `MojoGrimoire.Parse.helperSources` declares. -/
def helperNames : List Name := suiteNames ++ "assert_raises" :: heldBackFunctions ++ benchmarkNames

end MojoGrimoire.Core
