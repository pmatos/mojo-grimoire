import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of an assignment without `var` to a name of the standard library's
prelude (#411). With no variable or parameter of that name in scope, the
compiler finds the library's declaration, which may not change:
`immutablePlace`, before the value is typed, for `=` and each augmented
assignment. A variable or a parameter of that name is assigned as any other. A
name of no declaration keeps its earlier verdict. A struct or a function of
the program of that name hides the prelude's, and an assignment to it is
`immutablePlace` too (#431). Each verdict is the pinned compiler's for the
program, but where a comment says otherwise.
-/

namespace MojoGrimoireTest.Parse.PreludeTargets

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

private def mainOf (body : List String) : List String :=
  ["def main():"] ++ body.map ("    " ++ ·)

private def rejectsIn (ls : List String) (e : CheckError) (fn : String := "main") : Bool :=
  runLines ls == some (.rejected ⟨fn, e⟩)

private def rejects (body : List String) (e : CheckError) : Bool :=
  rejectsIn (mainOf body) e

private def prints (ls out : List String) : Bool :=
  runLines ls == some (.finished out)

-- Each name, assigned and augmented.
#guard preludeNames.all fun x =>
  rejects [s!"{x} = 5", "print(1)"] (.immutablePlace (.var x)) &&
  rejects [s!"{x} += 5", "print(1)"] (.immutablePlace (.var x))
-- The newly probed names have their own list, rather than relying only on
-- `preludeNames`, so removing one from the model cannot weaken this guard.
#guard ["Dict", "Optional", "Float64", "UInt", "Tuple", "Span", "Error", "Some",
    "Equatable", "Hashable", "ord", "chr", "hash", "swap", "repr", "reversed",
    "enumerate", "zip", "input"].all fun x =>
  rejects [s!"{x} = 5", "print(1)"] (.immutablePlace (.var x))
-- The traits of the prelude that #875 adds, by their own list too, for
-- `=` and `+=`; and every trait of the prelude is a prelude name.
#guard ["Absable", "AnyType", "Boolable", "Comparable", "Defaultable", "Deinitable",
    "Floatable", "FloatableRaising", "Identifiable", "Indexer", "Intable",
    "IntableRaising", "Iterable", "IterableOwned", "Iterator", "KeyElement",
    "RegisterPassable", "ReversibleRange", "Roundable", "Sized", "SizedRaising",
    "Writer"].all fun x =>
  rejects [s!"{x} = 1", "print(1)"] (.immutablePlace (.var x)) &&
  rejects [s!"{x} += 1", "print(1)"] (.immutablePlace (.var x))
#guard preludeTraits.all preludeNames.contains
#guard preludeTraits.length == 29
-- The names that are not traits and that #890 adds, by their own list
-- too, so that the guard above covers each.
#guard ["AddressSpace", "AnyOrigin", "BFloat16", "BorrowedFileDescriptor", "Byte", "Codepoint",
    "DType", "FileHandle", "Float16", "Float32", "Float4_e2m1fn", "Float8_e4m3fn",
    "Float8_e4m3fnuz", "Float8_e5m2", "Float8_e5m2fnuz", "Float8_e8m0fnu", "FloatLiteral",
    "ImmOpaquePointer", "ImmOrigin", "ImmPointer", "ImmSpan", "ImmStaticOrigin", "ImmStringSlice",
    "ImmStringSpan", "ImmUnsafeAnyOrigin", "ImmUntrackedOrigin", "ImmutAnyOrigin", "InlineLevel",
    "Int128", "Int16", "Int256", "Int32", "Int64", "Int8", "IntLiteral", "MutAnyOrigin",
    "MutOpaquePointer", "MutOrigin", "MutPointer", "MutSpan", "MutUnsafeAnyOrigin",
    "MutUntrackedOrigin", "Never", "OpaquePointer", "OptionalImmPointer", "OptionalMutPointer",
    "OptionalPointer", "Origin", "OriginSet", "ParameterList", "Pointer", "RawFileDescriptor",
    "SIMD", "SIMDLength", "Scalar", "Slice", "SomeTypeList", "StaticString", "StopIteration",
    "String", "StringSlice", "StringSpan", "TypeList", "UInt128", "UInt16", "UInt256", "UInt32",
    "UInt64", "UInt8", "UnsafeAnyOrigin", "UntrackedOrigin", "VariadicList", "VariadicPack",
    "__is_run_in_comptime_interpreter", "__mlir_attr", "__mlir_deferred_attr",
    "__mlir_deferred_type", "__mlir_op", "__mlir_type", "all", "alloc", "any", "ascii", "atof",
    "atol", "bin", "breakpoint", "debug_assert", "deinit", "divmod", "doc_hidden", "filter", "hash_bytes",
    "hex", "index", "iter", "map", "materialize", "next", "oct", "open", "partition", "rebind",
    "rebind_var", "reflect", "round", "slice", "sort", "std", "CallingConvention", "ImmAnyOrigin",
    "ImmUnsafeUntrackedOrigin", "MutUnsafeUntrackedOrigin", "UnsafeUntrackedOrigin"].all preludeNonTraits.contains
#guard preludeNonTraits.length == 144
#guard unsubscriptablePreludeNames.all fun (x, _) => preludeNonTraits.contains x
-- `List` reads as a type, so its assignment is outside the subset, where
-- the compiler reports `immutablePlace`.
#guard runLines (mainOf ["List = 1", "print(1)"]) == none
-- `deinit` is a name of the prelude as well as a convention (#78).
#guard rejects ["deinit = 1"] (.immutablePlace (.var "deinit"))
#guard rejects ["deinit += 1"] (.immutablePlace (.var "deinit"))
#guard rejects ["deinit[0] = 1"] (.immutablePlace (.index (.var "deinit") (.int 0)))
#guard rejects ["deinit[zz] = 1"] (.unknownVariable "zz")
#guard rejects ["deinit = 1", "var deinit = 2", "print(deinit)"]
  (.immutablePlace (.var "deinit"))
#guard prints (mainOf ["var deinit = 1", "deinit = 2", "deinit += 1", "print(deinit)"]) ["3"]
#guard prints (["def f(var deinit: Int) -> Int:", "    deinit = 4", "    return deinit"] ++
  mainOf ["print(f(3))"]) ["4"]
#guard prints (["def deinit() -> Int:", "    return 3"] ++ mainOf ["print(deinit())"]) ["3"]
-- A subscript of a prelude value whose type has no subscript is
-- `notAList` before its indices and its value; of a function, after its
-- indices' own errors, `immutablePlace`.
#guard rejects ["MutAnyOrigin[0] = 1"] (.notAList .unknown)
#guard rejects ["None[0] = 1"] (.notAList .noneType)
#guard rejects ["__is_run_in_comptime_interpreter[0] += 1"] (.notAList .bool)
#guard rejects ["std[zz] = 1"] (.notAList .unknown)
#guard rejects ["MutAnyOrigin[0][zz] = zz"] (.notAList .unknown)
#guard rejects ["print(zz)", "None[0] = 1"] (.unknownVariable "zz")
#guard rejects ["sort[0] = 1"] (.immutablePlace (.index (.var "sort") (.int 0)))
#guard rejects ["open[0] += 1"] (.immutablePlace (.index (.var "open") (.int 0)))
#guard rejects ["sort[zz] = 1"] (.unknownVariable "zz")
#guard prints (mainOf ["var std = [1]", "std[0] = 2", "print(std[0])"]) ["2"]
-- `None` and `__is_run_in_comptime_interpreter` type a value first, but
-- in an augmented assignment; its later errors still come after.
#guard rejects ["None = zz"] (.unknownVariable "zz")
#guard rejects ["__is_run_in_comptime_interpreter = zz"] (.unknownVariable "zz")
#guard rejects ["None += zz"] (.immutablePlace (.var "None"))
#guard rejects ["None = True"] (.immutablePlace (.var "None"))
#guard rejects ["var k: Int", "None = k"] (.immutablePlace (.var "None"))
#guard rejects ["MutAnyOrigin = zz"] (.immutablePlace (.var "MutAnyOrigin"))
-- Only a name of the value that names nothing in scope comes first: a
-- prelude name, a call the model does not know and a copy come after.
#guard rejects ["None = None"] (.immutablePlace (.var "None"))
#guard rejects ["None = Int"] (.immutablePlace (.var "None"))
#guard rejects ["None = [None]"] (.immutablePlace (.var "None"))
#guard rejects ["__is_run_in_comptime_interpreter = Int"]
  (.immutablePlace (.var "__is_run_in_comptime_interpreter"))
#guard rejects ["None = abs(1)"] (.immutablePlace (.var "None"))
#guard rejects ["var xs = [1, 2]", "None = xs"] (.immutablePlace (.var "None"))
#guard rejects ["None = sum"] (.unknownVariable "sum")
#guard rejects ["None = Int + zz"] (.unknownVariable "zz")
#guard rejects ["None = [None, zz]"] (.unknownVariable "zz")
#guard rejects ["None = None == zz"] (.unknownVariable "zz")
#guard rejectsIn (["@fieldwise_init", "struct P(Copyable):", "    var a: Int", "",
  "    def m(self):", "        None = Self"] ++ mainOf ["print(1)"])
  (.immutablePlace (.var "None")) "P.m"
-- A variable, a parameter, a struct or a function of the name hides it.
#guard prints (mainOf ["var index = 1", "index = 2", "index += 1", "print(index)"]) ["3"]
#guard prints (["def f(var String: Int) -> Int:", "    String = 4", "    return String"] ++
  mainOf ["print(f(3))"]) ["4"]
#guard prints (["def open() -> Int:", "    return 3"] ++ mainOf ["print(open())"]) ["3"]
#guard rejectsIn (["@fieldwise_init", "struct sort(Movable):", "    var x: Int"] ++
  mainOf ["sort = 1"]) (.immutablePlace (.var "sort"))
-- A variable, a parameter or a field named after a trait is assigned as
-- any other, and a function of that name is called as any other.
#guard prints (mainOf ["var Sized = 1", "Sized = 2", "print(Sized)"]) ["2"]
#guard prints (mainOf ["if True:", "    var Iterator = 1", "    Iterator = 2",
    "    print(Iterator)"]) ["2"]
#guard prints (["def f(var Sized: Int) -> Int:", "    Sized = 4", "    return Sized"] ++
  mainOf ["print(f(3))"]) ["4"]
#guard prints (["def Sized() -> Int:", "    return 3"] ++ mainOf ["print(Sized())"]) ["3"]
#guard prints (["@fieldwise_init", "struct S(Movable):", "    var Sized: Int"] ++
  mainOf ["var s = S(1)", "s.Sized = 2", "print(s.Sized)"]) ["2"]
#guard rejects ["if True:", "    var Sized = 1", "    print(Sized)", "Sized = 2"]
  (.immutablePlace (.var "Sized"))
#guard rejects ["Sized = zz"] (.immutablePlace (.var "Sized"))
#guard rejects ["print(zz)", "Sized = 5"] (.unknownVariable "zz")
-- A subscript of a trait is a subscript of a prelude name, as for
-- `Copyable[0] = 1`; the compiler's "types are not subscriptable" has no
-- class.
#guard rejects ["Sized[0] = 1"] (.immutablePlace (.index (.var "Sized") (.int 0)))
#guard rejects ["len -= 1"] (.immutablePlace (.var "len"))
#guard rejects ["min *= 2"] (.immutablePlace (.var "min"))
-- Before the value's own errors, after an earlier statement's.
#guard rejects ["len = zz"] (.immutablePlace (.var "len"))
#guard rejects ["len += True"] (.immutablePlace (.var "len"))
#guard rejects ["var k: Int", "len = k"] (.immutablePlace (.var "len"))
#guard rejects ["print(zz)", "len = 5"] (.unknownVariable "zz")
#guard rejects ["len = 5", "var len = 6", "print(len)"] (.immutablePlace (.var "len"))
-- In a nested block, a function and a method.
#guard rejects ["if True:", "    len = 5", "print(1)"] (.immutablePlace (.var "len"))
#guard rejectsIn (["def f() -> Int:", "    range = 5", "    return 1"] ++
  mainOf ["print(f())"]) (.immutablePlace (.var "range")) "f"
#guard rejectsIn (["@fieldwise_init", "struct S(Movable):", "    var x: Int",
    "    def m(self) -> Int:", "        abs = 5", "        return 1"] ++
  mainOf ["var s = S(1)", "print(s.m())"]) (.immutablePlace (.var "abs")) "S.m"
-- A variable or a parameter of the name is assigned as any other.
#guard prints (mainOf ["var len = 5", "len = 6", "len += 1", "print(len)"]) ["7"]
#guard prints (["def f(var len: Int) -> Int:", "    len = 4", "    return len"] ++
  mainOf ["print(f(3))"]) ["4"]
#guard rejectsIn (["def f(len: Int) -> Int:", "    len = 4", "    return len"] ++
  mainOf ["print(f(3))"]) (.immutablePlace (.var "len")) "f"
#guard prints (mainOf ["if True:", "    var min = 1", "    min = 2", "    print(min)"]) ["2"]
-- Not a prelude name: `unknownVariable`, the compiler's "use of unknown
-- declaration" for `+=`; its "implicit declaration" for `=` has no class.
#guard rejects ["y = 5"] (.unknownVariable "y")
#guard rejects ["InlineArray = 5"] (.unknownVariable "InlineArray")
#guard rejects ["Set = 5"] (.unknownVariable "Set")
#guard rejects ["sum += 5"] (.unknownVariable "sum")
-- A function of the program of that name, assigned to, is `immutablePlace`
-- too (#431), where #409 ruled it outside while functions as values were
-- excluded.
#guard rejectsIn (["def len() -> Int:", "    return 3"] ++ mainOf ["len = 5"])
  (.immutablePlace (.var "len"))

end MojoGrimoireTest.Parse.PreludeTargets
