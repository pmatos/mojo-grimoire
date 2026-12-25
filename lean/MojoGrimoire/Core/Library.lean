import MojoGrimoire.Core.IteratorGenerics
import MojoGrimoire.Core.Syntax

/-!
The names of the generic types of the standard library that are declared by
a text in the language (#1770, `MojoGrimoire.Parse.libraryStructs`).

A type such as `Dict[Int, Bool]` is a struct named by its text, like a type
of tuples. What such a type needs besides, and no program can name, is a
type of the same kind: `Hasher[T]` holds the functions that give the hash of
a `T`.
-/

namespace MojoGrimoire.Core

/-- The name of the generic type `g` applied to the types written `args`. -/
def appliedName (g : Name) (args : List String) : Name := g ++ "[" ++ ", ".intercalate args ++ "]"

/-- The generic type that the name `s` applies, if any: `Dict` of
`Dict[Int, Bool]`. -/
def genericOf? (s : Name) : Option Name :=
  if s.endsWith "]" then some (s.takeWhile (· != '[')).toString else none

/-- The type of the shared owners of a value (#1822). -/
def sharedOwner : Name := "ArcPointer"

/-- The type of what such owners share, which no program can name. -/
def sharedCell : Name := "ArcCell"

/-- The type of memory that a program manages itself (#1822). -/
def allocationOwner : Name := "Allocation"

/-- The type of a request for such memory. -/
def layoutOwner : Name := "Layout"

/-- The type of memory that does not know how large it is. -/
def thinOwner : Name := "ThinAllocation"

/-- The type of the single owner of a value (#1822). -/
def singleOwner : Name := "OwnedPointer"

/-- The generic types that hold a hash table, the pairs of one, the hash of
a value, the search for a value in another, a shared owner and what such owners
share, memory and a request for it, an atomic value, a fixed number of values,
the collections of #2061 and the iterators, with the number of their arguments. -/
def libraryGenerics : List (Name × Nat) :=
  [("Dict", 2), ("DictEntry", 2), ("StringDict", 1), ("Set", 1), ("Hasher", 1), ("Contains", 2), ("SetLiteral", 1), ("Atomic", 1),
   (sharedOwner, 1), (sharedCell, 1), (allocationOwner, 1), (layoutOwner, 1), (thinOwner, 1), (singleOwner, 1),
   ("StaticTuple", 2), ("IndexList", 1), ("Counter", 1), ("CountTuple", 1), ("CounterLiteral", 1), ("Deque", 1),
   ("LinkedList", 1), ("BinaryHeap", 1), ("BitSet", 1), ("DictKeyError", 1), ("EmptyOptionalError", 1)] ++ iteratorGenerics

/-- The number of the arguments of the generic type `g`, if it is one of
`libraryGenerics`. -/
def libraryArity (g : Name) : Option Nat := libraryGenerics.lookup g

/-- Whether the generic type `g` of the library takes `n` types: as many as
`libraryGenerics` says, and a variant or a `zip` any number (#2059). -/
def libraryTakes (g : Name) (n : Nat) : Bool := libraryArity g == some n || (g == "Variant" || g == "_ZipIterator") && n != 0

/-- Whether `s` names one of `libraryGenerics` applied to its arguments, or a
type of t-strings (`MojoGrimoire.Core.templatePrefix`), whose arguments are
numbers, so that no program names one. -/
def isLibraryName (s : Name) : Bool :=
  (s.startsWith "Dict[" || s.startsWith "DictEntry[" || s.startsWith "StringDict[" || s.startsWith "Set[" || s.startsWith "Hasher[" ||
    s.startsWith "Writer[" || s.startsWith "SomeHasher[" ||
    s.startsWith "Contains[" || s.startsWith "SetLiteral[" || s.startsWith "Never[" || s.startsWith "Atomic[" ||
    s.startsWith "ArcPointer[" || s.startsWith "ArcCell[" || s.startsWith "Allocation[" || s.startsWith "Layout[" ||
    s.startsWith "ThinAllocation[" || s.startsWith "OwnedPointer[" ||
    ["Variant[", "StaticTuple[", "IndexList[", "Counter[", "CountTuple[", "CounterLiteral[",
      "Deque[", "LinkedList[", "BinaryHeap[", "BitSet[", "DictKeyError[", "EmptyDictError[", "EmptyOptionalError["].any (s.startsWith ·) ||
    s.startsWith "_" && iteratorGenerics.any (fun (g, _) => s.startsWith (g ++ "[")) ||
    s.startsWith "TString[" && (s.drop 8).toString.all fun c => c.isDigit || c == ',' || c == ']') && s.endsWith "]"

/-- Whether `t` is a type of shared owners. -/
def isSharedOwner : Ty → Bool
  | .struct s => s.startsWith "ArcPointer[" && s.endsWith "]"
  | _ => false

/-- Whether `t` is the type of an owner that shares its value with nothing. -/
def ownsAlone : Ty → Bool
  | .struct s => genericOf? s == some singleOwner
  | _ => false

/-- Whether `s` is the type of the owners of a value, shared or single. -/
def ownsValue (s : Name) : Bool := genericOf? s == some sharedOwner || genericOf? s == some singleOwner

/-- Whether `s` is the type of an owner of memory: of a value, or of places for
values. -/
def ownsMemory (s : Name) : Bool :=
  ownsValue s || genericOf? s == some allocationOwner || genericOf? s == some thinOwner

/-- Whether `s` is a type of the library with memory of the program's own among
its arguments, such as `Optional[Allocation[Int]]`, that holds a value of it. -/
def holdsAllocation (s : Name) : Bool :=
  s.endsWith "]" && !(s.startsWith "$" || s.startsWith "Layout[") &&
    ["[Allocation[", " Allocation[", "[ThinAllocation[", " ThinAllocation["].any fun part => (s.splitOn part).length > 1

/-- Whether a value of the type `t` holds memory of the program's own (#1822):
it is such memory, or what the library makes of such values. -/
def givenAway : Ty → Bool
  | .struct s => s.startsWith "Allocation[" || s.startsWith "ThinAllocation[" || holdsAllocation s
  | .list t | .array t _ => givenAway t
  | _ => false

/-- The types that `MojoGrimoire.Parse.inputLibrary` declares under a name that
no program can write (#1821): that of `stdout`, and `ErrNo`, `FileHandle`, `Path`, `IOError`
and `IOErrorKind` for a program that does not import the name or that declares a type of the same name
itself; and those that `MojoGrimoire.Parse.buildLibrary` declares for another
name that the program imports. -/
def hiddenFileTypes : List Name :=
  ["BorrowedFileDescriptor", "FileHandle", "Path", "Level", "SourceLocation", "stat_result", "NamedTemporaryFile",
   "TemporaryDirectory", "ErrNo", "IOError", "IOErrorKind"].map (appliedName · [])

/-- The name in the library of the type that `hiddenFileTypes` has as `x`, if it does. -/
def hiddenFile? (x : Name) : Option Name :=
  if hiddenFileTypes.contains x then some (x.dropEnd 2).toString else none

/-- The name of the type of the library's hashers, `DefaultHasher`. -/
def hasherName : Name := "Hasher[]"

/-- The name by which a program imports the type of the library's hashers
(#2056). -/
def defaultHasher : Name := "DefaultHasher"

/-- The callee of the call that stands, in what the library makes of a struct,
for the use of a field whose type lacks the trait `k` (#2056). No program can
write it. A function that a program runs cannot be made with it. -/
def lacking (k : Name) : Name := "$lacks$" ++ k

/-- The trait that the callee `f` says is lacking (`lacking`). -/
def lackedTrait? (f : Name) : Option Name := (f.dropPrefix? "$lacks$").map (·.toString)

/-- The name of the type of a parameter that takes any `Writer` (#2056). -/
def writerName : Name := "Writer[]"

/-- The name of the type `Never` of the calls that never return (#1906), which
has no values. -/
def neverName : Name := "Never[]"

/-- The hidden variable that starts the body of the loop after a call that
never returns, which no program can name (`MojoGrimoire.Parse.useForever`). -/
def foreverName : Name := "$never"

mutual
/-- Whether the statement `s` only fills hidden variables, as those do that
stand for a part of the expression of the statement after them. -/
def hiddenStmt : Stmt → Bool
  | .decl x _ _ | .refDecl x _ => x.startsWith "$" || isTempName x
  | .assign (.var x) _ => x.startsWith "$"
  | .ifElse _ a b => hiddenBlock a && hiddenBlock b
  | _ => false

/-- Whether each statement of the block `b` does. -/
def hiddenBlock : List Stmt → Bool
  | [] => true
  | s :: rest => hiddenStmt s && hiddenBlock rest
end

/-- Whether `c` is the test of an `if` of the program, and not what tells the
kind of another statement, such as `$try`. -/
def isTest : Expr → Bool
  | .call f _ => !f.startsWith "$" || f == "$ifcase"
  | _ => true

/-- Whether the `else` block `b` of the `if` with the test `c` is an `elif`: an
`if` alone, but for what its test needs. A block that is not one ends in
another statement (`MojoGrimoire.Parse.elseBlock`). The test of an `elif` is a
block of its own, whose values die once it is known (#1906). -/
def isElif (c : Expr) (b : List Stmt) : Bool :=
  match b.getLast? with
  | some (.ifElse d _ _) => isTest c && isTest d && hiddenBlock b.dropLast
  | _ => false

/-- The name of the function `g` of the prelude for arguments of the types
written `args` (#1824), which no program can write. A text of the library
declares each one that a program calls. -/
def functionName (g : Name) (args : List String) : Name := appliedName ("$" ++ g) args

/-- The function that the statement `assert c, m` calls with its condition and
its message. No expression can name it, since `assert` is a keyword. -/
def assertCall : Name := "assert"

/-- The functions of the prelude that a text of the library declares, one
declaration for each list of types of their arguments. -/
def libraryFunctions : List Name :=
  ["min", "max", "abs", "round", "divmod", "pow", "swap", "any", "all", "hex", "bin", "oct",
   "repr", "sort", "chr", assertCall, "deinit"]

/-- The functions of `std.math` that a text of the library declares, as
those of the prelude. Only a program that imports one has it. -/
def mathFunctions : List Name :=
  ["sqrt", "floor", "ceil", "trunc", "copysign", "remainder", "fma", "clamp", "ceildiv",
   "align_up", "align_down", "isclose", "isnan", "isinf", "isfinite", "modf", "frexp", "ldexp",
   "gcd", "lcm", "factorial", "comb", "perm", "exp", "log", "sin", "cos"]

/-- The asserts of `std.testing` that a text of the library declares. Only a
program that imports one has it. -/
def assertFunctions : List Name :=
  ["assert_equal", "assert_not_equal", "assert_true", "assert_false", "assert_almost_equal"]

/-- The functions of `std.sys` that give the size of a type and the multiple
that its addresses are of. Only a program that imports one has it. -/
def layoutFunctions : List Name := ["size_of", "align_of"]

/-- The types of `std.memory` that own a value. Only a program that imports
one has it. -/
def importedOwners : List Name := [sharedOwner, singleOwner, allocationOwner, thinOwner, layoutOwner]

/-- The functions of `std.memory` that give and take back such memory. Only a
program that imports one has it. -/
def allocationFunctions : List Name := ["alloc", "dealloc"]

/-- The function of `std.memory.alloc` that gives memory without an owner. -/
def bareAllocation : Name := "unsafe_alloc"

/-- The functions of `std.memory` that give memory of the function that runs. -/
def stackFunctions : List Name := ["stack_allocation", "unsafe_stack_allocation"]

/-- The functions of `std.memory` that move or copy values to memory that holds
none. An argument in brackets says whether the two may overlap. -/
def fillingFunctions : List Name := ["unsafe_uninit_move_n", "unsafe_uninit_copy_n"]

/-- The functions of `std.memory` that copy, fill, compare and end what is in
memory (#1822). Only a program that imports one has it. -/
def blockFunctions : List Name :=
  ["unsafe_memcpy", "unsafe_memmove", "unsafe_memset", "unsafe_memset_zero", "unsafe_memcmp", "unsafe_destroy_n",
   "forget_deinit"] ++ fillingFunctions

/-- The functions of `std.bit` that turn the bits of an integer by a count in
brackets. -/
def turnFunctions : List Name := ["rotate_bits_left", "rotate_bits_right"]

/-- The functions of `std.bit` on the bits of an integer (#1906), which a text
of the library declares as those of `std.math`. -/
def bitFunctions : List Name :=
  ["count_leading_zeros", "count_trailing_zeros", "pop_count", "bit_reverse", "byte_swap", "bit_not",
   "bit_width", "log2_floor", "log2_ceil", "next_power_of_two", "prev_power_of_two"] ++
    turnFunctions

/-- The functions of `std.itertools`, which make an iterator (#1825). -/
def iterationFunctions : List Name :=
  ["count", "take", "drop", "take_while", "drop_while", "cycle", "repeat", "product"]

/-- The functions of `std.sys` that a text of the library declares. -/
def exitFunctions : List Name := ["exit"]

/-- The functions of `std.sys` that only advise the machine (#1906). -/
def adviceFunctions : List Name := ["prefetch"]

/-- The operations of an `Atomic`, by their names (#1906). -/
def atomicOperations : List Name := ["load", "store", "fetch_add", "fetch_sub", "max", "min", "compare_exchange"]

/-- The method that the call `Atomic[T].m(…)` runs: for an operation, one that
takes the pointer or the `Atomic` as an argument, whose name no program can
write. -/
def pointedForm (m : Name) : Name := if atomicOperations.contains m then "$" ++ m else m

/-- The orderings that an operation of an `Atomic` can name, from the one that
orders nothing else to the one that all agree on, which is the default (#2069). -/
def orderings : List (Name × Int) :=
  [("relaxed", 0), ("acquire", 1), ("release", 2), ("acquire_release", 3), ("sequential", 4)]

/-- The method that the operation `m` of an `Atomic` with an ordering runs, which
takes the number of the ordering before its arguments. No program can write
its name. -/
def orderedForm (m : Name) : Name := "$ordered " ++ m

/-- The operation whose form with an ordering is named `m`. -/
def orderedForm? (m : Name) : Option Name :=
  if m.startsWith (orderedForm "") then some (m.drop (orderedForm "").length).toString else none

/-- What the callee of `Atomic[T].m(…)` starts with, before the name of the
method, until the type is known. The call stands as the argument of `T(…)`. -/
def staticMark : String := "$static "

/-- The functions of `std.os` on the environment (#1906). -/
def environmentFunctions : List Name := ["getenv", "setenv", "unsetenv"]

/-- The functions of `std.time` that read the clock or wait (#1906). -/
def clockFunctions : List Name :=
  ["perf_counter_ns", "perf_counter", "monotonic", "global_perf_counter_ns", "sleep"]

/-- The functions of the library that a program must import. -/
def importedFunctions : List Name :=
  mathFunctions ++ assertFunctions ++ bitFunctions ++ allocationFunctions ++ bareAllocation :: stackFunctions ++ blockFunctions ++ exitFunctions ++ adviceFunctions ++
    environmentFunctions ++ clockFunctions ++ iterationFunctions

/-- The functions of `std.memory` that are operations on vectors (#1813). Only
a program that imports one has it. -/
def memoryFunctions : List Name := ["bitcast", "pack_bits"]

/-- The function that writes to a writer what `repr` gives for a value. -/
def reprWriter : Name := "write_repr"

/-- The functions that the texts of `libraryFunctions` call, which no
program can name. -/
def libraryHelpers : List Name :=
  [reprWriter, "swap_pointees", "unsafe_write_move_from", "hold", "sort_part", "sort_less", "sort_swap", "sort_insert", "sort_stable",
   "sort_merge", "otherType", "flush", "copied", "given", "moved"]

/-- The constructors, operators and methods of a list that a text of the
library declares, one declaration for each type of the elements (#1891). -/
def listFunctions : List Name :=
  ["listFilled", "listReserved", "listUnset", "listSum", "listAdd", "listProduct", "listRepeat",
   "listFind", "listEach", "listEachRead", "listEqual", "listEqualReflected", "arrayFilled", "arrayMade",
   "arrayEqual", "arrayEqualReflected", "arrayBefore", "arrayBeforeReflected",
   "arrayDefault", "arrayBuilt", "arrayEach", "arrayEachRead"]

/-- The name of the method that makes an array of `n` elements of a list
that holds as many, and moves none. -/
def toArrayName (n : Nat) : Name := "$toArray" ++ toString n

/-- The number of elements in the name `m`, if it is one of `toArrayName`. -/
def toArrayLength? (m : Name) : Option Nat :=
  if m.startsWith "$toArray" then (m.drop "$toArray".length).toNat? else none

/-- The callee of a call of the method `m` of a list whose elements lack what
it needs of them, or, when `unproven` holds, whose elements are of a type
parameter that no bound gives it. -/
def unmetCallee (unproven : Bool) (m : Name) : Name :=
  (if unproven then "$unproven " else "$unmet ") ++ m

/-- The method that the callee `f` stands for, if it is one of a call whose
elements lack what it needs (`unmetCallee`), after whether that is unproven. -/
def unmetMethod? (f : Name) : Option (Bool × Name) :=
  [(false, "$unmet "), (true, "$unproven ")].findSome? fun (unproven, mark) =>
    if f.startsWith mark then some (unproven, (f.drop mark.length).toString) else none

/-- The function of `libraryFunctions`, `importedFunctions`, `libraryHelpers`
or `listFunctions` that `f` names, with the text of the types of its
arguments, if it is one (`functionName`). -/
def libraryFunction? (f : Name) : Option (Name × String) := do
  guard (f.startsWith "$")
  let g := ((← genericOf? f).drop 1).toString
  guard (libraryFunctions.contains g || importedFunctions.contains g || libraryHelpers.contains g ||
    listFunctions.contains g)
  pure (g, ((f.drop (g.length + 2)).dropEnd 1).toString)

/-- The names of `std.sys` that ask about the build (#1947), which a text of
the library declares (`MojoGrimoire.Parse.buildSource`). -/
def buildFunctions : List Name :=
  ["CompilationTarget", "is_defined", "get_defined_int", "get_defined_bool", "is_gpu", "is_nvidia_gpu", "is_amd_gpu",
   "is_apple_gpu", "has_accelerator", "simd_width_of", "simd_byte_width", "simd_bit_width", "bit_width_of", "is_64bit",
   "is_32bit", "_RegisterPackType"]

/-- Those whose answer depends on how a type lies in memory. -/
def layoutQuestions : List Name := ["simd_width_of", "bit_width_of"]

/-- The number of bytes in a vector register of the processor. -/
def registerBytes : Nat := 16

/-- The module that declares the name `x` of `buildFunctions`, where `std.sys`
does not export it. -/
def questionModule (x : Name) : String :=
  if ["is_64bit", "is_32bit"].contains x then "std.sys.info"
  else if x == "_RegisterPackType" then "std.sys.intrinsics" else "std.sys"

/-- The functions of `std.sys` that run instructions of the machine. The model
has some of those that `llvm_intrinsic` names
(`MojoGrimoire.Parse.intrinsicSource`). A program that calls another one only
where it is not reached is in the subset. -/
def machineFunctions : List Name := ["inlined_assembly", "llvm_intrinsic"]

/-- The names of `std.random` that a text of the library declares
(`MojoGrimoire.Parse.randomSource`, #2048). -/
def randomNames : List Name :=
  ["seed", "random_ui64", "random_si64", "random_float64", "randint", "rand", "randn", "randn_float64",
   "shuffle", "Random"]

/-- How the message starts for a program that ends by a crash, which prints a
report of the machine that no rule gives (#172). -/
def crashReport : String := "the report of "

/-- The small functions and constants of the library that a text of the library
declares (`MojoGrimoire.Parse.smallSource`, #2079), each with a module that has
it. Every file has `debug_assert`, `breakpoint` and `InlineLevel` without an import. -/
def smallNames : List (Name × String) :=
  [("debug_assert", "std.builtin.debug_assert"), ("breakpoint", "std.builtin.breakpoint"),
   ("InlineLevel", "std.builtin.inline_level"),
   ("platform_map", "std.sys.info"),
   ("get_defined_string", "std.sys"), ("optimization_level", "std.sys.compile"),
   ("debug_level", "std.sys.compile"), ("sanitize_address", "std.sys.compile"),
   ("SourceLocation", "std.reflection"), ("source_location", "std.reflection"),
   ("get_function_name", "std.reflection"), ("global_constant", "std.builtin.globals"),
   ("Level", "std.logger"), ("Logger", "std.logger"),
   ("default_level", "std.logger.logger"), ("DEFAULT_LEVEL", "std.logger.logger")] ++
    ["max_finite", "min_finite", "max_or_inf", "min_or_neg_inf", "inf", "neg_inf", "nan"].map (·, "std.utils.numerics") ++
    [("abort", "std.os"), ("sep", "std.os"), ("dir_separator", "std.pathlib.path")] ++ randomNames.map (·, "std.random")

end MojoGrimoire.Core
