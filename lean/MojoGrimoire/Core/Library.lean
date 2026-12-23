import MojoGrimoire.Core.Syntax

/-!
The names of the generic types of the standard library that are declared by
a text in the language (#1770, `MojoGrimoire.Parse.libraryStructs`).

Such a type is a struct named by its text, like a type of tuples. No program
can write the ones here: `Hasher[]` is the hasher that a `__hash__` takes,
and `Hasher[T]` holds the functions that give the hash of a `T`.
-/

namespace MojoGrimoire.Core

/-- The name of the generic type `g` applied to the types written `args`. -/
def appliedName (g : Name) (args : List String) : Name := g ++ "[" ++ ", ".intercalate args ++ "]"

/-- The generic type that the name `s` applies, if any: `Hasher` of
`Hasher[Bool]`. -/
def genericOf? (s : Name) : Option Name :=
  if s.endsWith "]" then some (s.takeWhile (· != '[')).toString else none

/-- The generic types that a text of the library declares. -/
def libraryGenerics : List Name := ["Hasher"]

/-- Whether `s` names one of `libraryGenerics` applied to its arguments. -/
def isLibraryName (s : Name) : Bool := (s.startsWith "Hasher[" || s.startsWith "Never[") && s.endsWith "]"

/-- The name of the type of the hashers that a `__hash__` takes. -/
def hasherName : Name := "Hasher[]"

/-- The name of the type `Never` of the calls that never return (#1906), which
has no values. -/
def neverName : Name := "Never[]"

/-- The name of the function `g` of the prelude for arguments of the types
written `args` (#1824), which no program can write. A text of the library
declares each one that a program calls. -/
def functionName (g : Name) (args : List String) : Name := appliedName ("$" ++ g) args

/-- The functions of the prelude that a text of the library declares, one
declaration for each list of types of their arguments. -/
def libraryFunctions : List Name :=
  ["min", "max", "abs", "round", "divmod", "pow", "swap", "any", "all", "hex", "bin", "oct",
   "repr", "sort"]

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

/-- The functions of `std.sys` that a text of the library declares. -/
def exitFunctions : List Name := ["exit"]

/-- The functions of `std.os` on the environment (#1906). -/
def environmentFunctions : List Name := ["getenv", "setenv", "unsetenv"]

/-- The functions of `std.time` that read the clock or wait (#1906). -/
def clockFunctions : List Name :=
  ["perf_counter_ns", "perf_counter", "monotonic", "global_perf_counter_ns", "sleep"]

/-- The functions of the library that a program must import. -/
def importedFunctions : List Name :=
  mathFunctions ++ assertFunctions ++ bitFunctions ++ exitFunctions ++
    environmentFunctions ++ clockFunctions

/-- The functions that the texts of `libraryFunctions` call, which no
program can name. -/
def libraryHelpers : List Name :=
  ["sort_part", "sort_less", "sort_swap", "sort_insert", "sort_stable", "sort_merge"]

/-- The function of `libraryFunctions`, `importedFunctions` or
`libraryHelpers` that `f` names, with the text of the types of its arguments,
if it is one (`functionName`). -/
def libraryFunction? (f : Name) : Option (Name × String) := do
  guard (f.startsWith "$")
  let g := ((← genericOf? f).drop 1).toString
  guard (libraryFunctions.contains g || importedFunctions.contains g || libraryHelpers.contains g)
  pure (g, ((f.drop (g.length + 2)).dropEnd 1).toString)

end MojoGrimoire.Core
