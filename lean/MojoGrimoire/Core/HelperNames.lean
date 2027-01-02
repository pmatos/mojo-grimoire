import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Names

/-!
The names of the library that a text of the library declares: those that help to test and
to measure a program (#2053, #2055), those of `std.random`, the locks and the small ones (#2079).
-/

namespace MojoGrimoire.Core

/-- The names of `std.testing` for test suites (#2053), which a text of the
library declares (`MojoGrimoire.Parse.helperSources`). -/
def suiteNames : List Name := ["TestSuite", "TestResult", "TestReport", "TestSuiteReport"]

/-- The names of `std.benchmark` that hold a value back from the optimizer
(#2055), which a text of the library declares too. -/
def heldBackFunctions : List Name := ["keep", "black_box", "clobber_memory"]

/-- The function that the text of `x`, one of `heldFunctions`, calls for its instruction of the
machine, which compile-time code cannot run (`MojoGrimoire.Comptime.needsProcessor`). -/
def heldInstruction (x : Name) : Name := "_instruction_of_" ++ x

/-- The names of `std.base64` (#2511), which a text of the library declares
(`MojoGrimoire.Parse.baseSources`). -/
def baseNames : List Name := ["b64encode", "b64decode", "b16encode", "b16decode"]

/-- The functions of `std.sys.intrinsics` that read or write the lanes of a vector each at its
own place in memory (#2512), which a text of the library declares
(`MojoGrimoire.Parse.vectorMemorySources`). -/
def vectorMemoryNames : List Name :=
  ["masked_load", "masked_store", "compressed_store", "strided_load", "strided_store", "gather", "scatter"]

/-- The functions of `std.sys.intrinsics` that tell the optimizer something (#2512). -/
def hintNames : List Name := ["likely", "unlikely", "expect", "assume"]

/-- The types of the fields of `PrefetchOptions` (#2512). -/
def prefetchParts : List Name := ["PrefetchRW", "PrefetchLocality", "PrefetchCache"]

/-- The functions that count, multiply and scale numbers and `FastDiv` (#2513), which a text of the
library declares (`MojoGrimoire.Parse.numberHelperSources`), by a module that has them. -/
def numberHelperNames : List (String × List Name) :=
  [("std.math", ["iota", "logb", "mulhi", "mulwide", "recip", "scalb", "ulp"]),
   ("std.math.polynomial", ["polynomial_evaluate"]),
   ("std.math.uutils", ["ualign_down", "ualign_up", "uceildiv", "udivmod", "udivmod_unchecked", "ufloordiv", "umod"]),
   ("std.bit.mask", ["is_negative", "splat"]), ("std.utils.fast_div", ["FastDiv"])]

/-- The functions of the library whose texts call a `heldInstruction`. -/
def heldFunctions : List Name := "b64encode" :: vectorMemoryNames ++ heldBackFunctions

/-- The names of `std.benchmark.benchmark` (#2055): `run`, and what its report
is made of. -/
def measuringNames : List Name := ["run", "Report", "Unit", "Batch"]

/-- The names of `std.benchmark.bencher` (#2055): `Bench` and its settings. -/
def benchNames : List Name :=
  ["Bench", "BenchConfig", "BenchId", "Bencher", "BenchMetric", "BenchmarkInfo", "Format", "Mode", "ThroughputMeasure"]

/-- The names of `std.benchmark` that measure functions, which a text of the
library declares (`MojoGrimoire.Parse.benchmarkSources`). -/
def benchmarkNames : List Name := measuringNames ++ benchNames

/-- The types of `std.testing.prop.strategy` that are made by the methods which the
library gives to vectors, lists and texts there (#2508). -/
def strategyTypes : List Name := ["_SIMDStrategy", "_ListStrategy", "_StringStrategy"]

/-- The names of `std.testing.prop` (#2508), which a text of the library declares
(`MojoGrimoire.Parse.propertySources`). -/
def propertyNames : List Name :=
  ["Rng", "Strategy", "PropTest", "PropTestConfig", "_PropTestError", "_CodepointStrategy"] ++ strategyTypes

/-- Every name that `MojoGrimoire.Parse.helperSources` declares. -/
def helperNames : List Name :=
  suiteNames ++ "assert_raises" :: heldBackFunctions ++ benchmarkNames ++ propertyNames

/-- The names of `std.random` that a text of the library declares
(`MojoGrimoire.Parse.randomSource`, #2048). -/
def randomNames : List Name :=
  ["seed", "random_ui64", "random_si64", "random_float64", "randint", "rand", "randn", "randn_float64",
   "shuffle", "Random", "NormalRandom"]

/-- The name of the function `abs` of `std.complex` (#2507), which is not that of the prelude. -/
def complexAbs : Name := Name.unwritten "abs"

/-- The names of `std.complex`, which a text of the library declares
(`MojoGrimoire.Parse.complexSource`, #2507). -/
def complexNames : List Name := ["ComplexSIMD", "ComplexScalar", "ComplexFloat32", "ComplexFloat64", complexAbs]

/-- The name of the struct of complex numbers in a program that imports the names `imported`: one that
no program needs where it does not import that of the type, which it may declare itself. -/
def complexStruct (imported : List Name) : Name :=
  if imported.contains "ComplexSIMD" then "ComplexSIMD" else Name.unwritten "ComplexSIMD"

/-- The names of `std.utils.lock` (#2510), which a text of the library declares
(`MojoGrimoire.Parse.lockSource`). -/
def spinLockNames : List Name := ["SpinWaiter", "BlockingSpinLock", "BlockingScopedLock"]

/-- The names of `std.experimental.sync.mutex` (#2510), which a text declares too. -/
def mutexNames : List Name := ["Mutex", "LockGuard"]

/-- The names of `std.ffi` for libraries that a program opens while it runs (`MojoGrimoire.Parse.dynamicSource`, #2506). -/
def dynamicNames : List Name := ["OwnedDLHandle", "_DLCallable", "RTLD", "default_rtld", "DEFAULT_RTLD"]

/-- What the texts of `dynamicNames` name besides these. A program that does not import such a name may
declare it itself, so the texts have it as `Name.ofLibrary` gives it then. -/
def besideDynamic : List Name := ["_DLCallable", "_DLHandle", "PathLike"]

/-- The small functions and constants of the library that a text of the library
declares (`MojoGrimoire.Parse.smallSource`, #2079), each with a module that has
it. Every file has `debug_assert`, `breakpoint`, `InlineLevel` and `CallingConvention` without an import. -/
def smallNames : List (Name × String) :=
  [("debug_assert", "std.builtin.debug_assert"), ("breakpoint", "std.builtin.breakpoint"),
   ("InlineLevel", "std.builtin.inline_level"), ("CallingConvention", "std.builtin.calling_convention"),
   ("AddressSpace", "std.memory"), ("OriginSet", "std.origin"),
   ("Ordering", "std.atomic"), ("PrefetchOptions", "std.sys.intrinsics"), ("time_function", "std.time"),
   ("platform_map", "std.sys.info"), ("StackTrace", "std.builtin.error"),
   ("get_defined_string", "std.sys"), ("get_defined_dtype", "std.sys"),
   ("num_logical_cores", "std.sys"), ("num_physical_cores", "std.sys"), ("num_performance_cores", "std.sys"),
   ("optimization_level", "std.sys.compile"), ("debug_level", "std.sys.compile"), ("sanitize_address", "std.sys.compile"),
   ("SourceLocation", "std.reflection"), ("source_location", "std.reflection"),
   ("is_trivially_copyable", "std.traits"), ("is_trivially_movable", "std.traits"), ("is_trivially_deinitable", "std.traits"),
   ("get_function_name", "std.reflection"), ("get_linkage_name", "std.reflection"), ("global_constant", "std.builtin.globals"),
   ("Level", "std.logger"), ("Logger", "std.logger"),
   ("default_level", "std.logger.logger"), ("DEFAULT_LEVEL", "std.logger.logger")] ++
    ["max_finite", "min_finite", "max_or_inf", "min_or_neg_inf", "inf", "neg_inf", "nan", "get_accum_type", "FPUtils"].map
      (·, "std.utils.numerics") ++
    [("Endian", "std.sys"), ("abort", "std.os"), ("getuid", "std.os"), ("PathLike", "std.os"), ("sep", "std.os"), ("dir_separator", "std.pathlib.path")] ++ randomNames.map (·, "std.random") ++
    complexNames.map (·, "std.complex") ++ baseNames.map (·, "std.base64") ++
    numberHelperNames.flatMap (fun (m, xs) => xs.map (·, m)) ++
    (vectorMemoryNames ++ hintNames ++ prefetchParts).map (·, "std.sys.intrinsics") ++ dynamicNames.map (·, "std.ffi") ++
    spinLockNames.map (·, "std.utils.lock") ++ mutexNames.map (·, "std.experimental.sync.mutex")

end MojoGrimoire.Core
