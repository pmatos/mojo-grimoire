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

/-- The generic types that hold a hash table, the pairs of one and the hash of
a value, with the number of their arguments. -/
def libraryGenerics : List (Name × Nat) := [("Dict", 2), ("DictEntry", 2), ("Hasher", 1)]

/-- The number of the arguments of the generic type `g`, if it is one of
`libraryGenerics`. -/
def libraryArity (g : Name) : Option Nat := libraryGenerics.lookup g

/-- Whether `s` names one of `libraryGenerics` applied to its arguments. -/
def isLibraryName (s : Name) : Bool :=
  (s.startsWith "Dict[" || s.startsWith "DictEntry[" || s.startsWith "Hasher[" || s.startsWith "Writer[") &&
    s.endsWith "]"

/-- The types that `MojoGrimoire.Parse.inputLibrary` declares under a name that
no program can write (#1821): that of `stdout`, and `FileHandle` and `Path` for
a program that does not import `Path` or that declares a type of the same name
itself. -/
def hiddenFileTypes : List Name :=
  ["BorrowedFileDescriptor", "FileHandle", "Path"].map (appliedName · [])

/-- The name of the type of the hashers that a `__hash__` takes. -/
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

/-- The name of the function `g` of the prelude for arguments of the types
written `args` (#1824), which no program can write. A text of the library
declares each one that a program calls. -/
def functionName (g : Name) (args : List String) : Name := appliedName ("$" ++ g) args

/-- The functions of the prelude that a text of the library declares, one
declaration for each list of types of their arguments. -/
def libraryFunctions : List Name :=
  ["min", "max", "abs", "round", "divmod", "pow", "swap", "any", "all", "hex", "bin", "oct",
   "repr", "sort", "chr"]

/-- The functions of `std.math` that a text of the library declares, as
those of the prelude. Only a program that imports one has it. -/
def mathFunctions : List Name :=
  ["sqrt", "floor", "ceil", "trunc", "copysign", "remainder", "fma", "clamp", "ceildiv",
   "align_up", "align_down", "isclose", "isnan", "isinf", "isfinite", "modf", "frexp", "ldexp",
   "gcd", "lcm", "factorial", "comb", "perm"]

/-- The asserts of `std.testing` that a text of the library declares. Only a
program that imports one has it. -/
def assertFunctions : List Name :=
  ["assert_equal", "assert_not_equal", "assert_true", "assert_false", "assert_almost_equal"]

/-- The functions of `std.bit` that turn the bits of an integer by a count in
brackets. -/
def turnFunctions : List Name := ["rotate_bits_left", "rotate_bits_right"]

/-- The functions of `std.bit` on the bits of an integer (#1906), which a text
of the library declares as those of `std.math`. -/
def bitFunctions : List Name :=
  ["count_leading_zeros", "count_trailing_zeros", "pop_count", "bit_reverse", "byte_swap", "bit_not",
   "bit_width", "log2_floor", "log2_ceil", "next_power_of_two", "prev_power_of_two"] ++
    turnFunctions

/-- The functions of the library that a program must import. -/
def importedFunctions : List Name := mathFunctions ++ assertFunctions ++ bitFunctions

/-- The functions of `std.memory` that are operations on vectors (#1813). Only
a program that imports one has it. -/
def memoryFunctions : List Name := ["bitcast", "pack_bits"]

/-- The function that writes to a writer what `repr` gives for a value. -/
def reprWriter : Name := "write_repr"

/-- The functions that the texts of `libraryFunctions` call, which no
program can name. -/
def libraryHelpers : List Name :=
  [reprWriter, "sort_part", "sort_less", "sort_swap", "sort_insert", "sort_stable", "sort_merge"]

/-- The constructors, operators and methods of a list that a text of the
library declares, one declaration for each type of the elements (#1891). -/
def listFunctions : List Name :=
  ["listFilled", "listReserved", "listMoved", "listSum", "listAdd", "listProduct", "listRepeat",
   "listFind", "listEach", "listEachRead", "arrayFilled"]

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
   "is_apple_gpu", "has_accelerator"]

/-- The functions of `std.sys` that run instructions of the machine, which the
model does not have. A program that calls one only where it is not reached is
in the subset. -/
def machineFunctions : List Name := ["inlined_assembly", "llvm_intrinsic"]

end MojoGrimoire.Core
