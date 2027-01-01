import MojoGrimoire.Core.BitFunctions
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.NumberFunctions
import MojoGrimoire.Core.ExactMath
import MojoGrimoire.Core.FoldedIndices
import MojoGrimoire.Check.MlirErrors
import MojoGrimoire.Check.SystemCalls

/-!
The calls of the functions of numbers that no operator gives (#1824), which
no program can write: only the texts of the library's functions do. Each
takes numbers of one type, and is named by the function and that type. The
signatures of those functions of the prelude that a call does not fit are
here too, for the error that the call gives.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee of the function `f` of the numbers of the type `t`. -/
def numberCallee (f : Name) (t : NumTy) : Name := "$number$" ++ f ++ "$" ++ t.key

/-- The signature of the function `g` of a codepoint's number of the type `t`
(#1820): the text of the codepoint, and whether there is one. -/
def codepointSig (g : Name) (t : Ty) : Option Signature :=
  match g with
  | "deinit" => some ⟨none, [⟨.owned, "value", .struct "Deinitable"⟩], .noneType, none, false⟩
  | "chr" => some (readingSig [t] .string)
  | "haschr" => some (readingSig [t] .bool)
  | _ => none

/-- The function and the type of the numbers that the callee `f` names, if
it is a `numberCallee`. -/
def numberCall? (f : Name) : Option (Name × NumTy) :=
  if !f.startsWith "$number$" then none else
  match f.splitOn "$" with
  | ["", "number", g, k] => (NumTy.ofKey? k).map (g, ·)
  | _ => none

/-- The names of the functions of numbers: those of one or two floating-point
numbers, those whose steps depend on the type and whether they have a result,
the next number, those with some known results and whether a result is one, the
product and sum of three, a number times a power of two, the
root of an integer, its digits in a base, a power by a modulus and whether
there is one, those of the bits of an integer and a turn of them, and the end
of the run with an integer as its code. -/
def numberFunctions : List Name :=
  floatFunctions.map (·.1) ++ scalarFunctions.map (·.1) ++ floatPairFunctions.map (·.1) ++
    bitFunctionTable.map (·.1) ++ knownMath ++ knownMath.map ("has" ++ ·) ++
    ["hassin", "hascos", "next", "fma", "scale", "root", "digits", "powmod", "haspowmod", "turn", "stop",
      "enter", "leave", "fence"]

/-- The start of the name of the function of numbers that an operation on indices is (#2505). -/
def indexMark : String := "index."

/-- The operation on indices that the function of numbers `g` is, if it is one. -/
def indexFunction? (g : Name) : Option Name := (g.dropPrefix? indexMark).map (·.toString)

/-- The signature of the callee `f` when it is a function of numbers. -/
def numberSig (f : Name) : Option Signature := do
  let (g, t) ← numberCall? f
  if let some sig := codepointSig g (.num t) then return sig
  if let some op := indexFunction? g then
    return readingSig (List.replicate (← if op == foldedOperation || op == keptOperation then some 1 else indexOperands? op) .int) .int
  guard (numberFunctions.contains g)
  let t := Ty.num t
  match g with
  | "stop" => some (readingSig [t] .noneType)
  | "fence" => some (readingSig [t] .noneType)
  | "enter" | "leave" => some (readingSig [.int, .int, t] .noneType)
  | "digits" => some (readingSig [t, .int] .string)
  | "turn" => some (readingSig [t, .int] t)
  | "powmod" | "fma" => some (readingSig [t, t, t] t)
  | "copysign" | "remainder" | "next" => some (readingSig [t, t] t)
  | "scale" => some (readingSig [t, .num (.int .int32)] t)
  | "haspowmod" => some (readingSig [t, t, t] .bool)
  | "hassin" | "hascos" => some (readingSig [t] .bool)
  | g =>
    let asks := knownMath.any ("has" ++ · == g)
    let pair := knownPairFunctions.any fun p => p == g || "has" ++ p == g
    some (readingSig (if pair then [t, t] else [t]) (if asks then .bool else t))

/-- The start of the name that a call of a function that a program imports
gets when its arguments do not fit, which no program can write. -/
def misfitMark : String := "$misfit "

/-- The start of the name of such a call whose arguments are numbers, but not
of the kind that the function needs. -/
def unmetMark : String := "$unmet "

/-- The start of the name of a callee for a call whose `where` clause nothing at the call proves. -/
def unprovenMark : String := "$unproven "

/-- The kind of numbers that the function `f` of `std.math` or `std.bit` needs,
when there is one: floating-point numbers (`true`) or integers. -/
def numbersOfKind (f : Name) : Option Bool :=
  match f with
  | "remainder" | "frexp" | "ldexp" | "log" | "sin" | "cos" => some true
  | "align_up" | "align_down" => some false
  | f => if knownMath.contains f then some true else if bitFunctions.contains f then some false else none

/-- The error of the callee `f` when its name starts with `unmetMark` or `unprovenMark`, or is that of
an operation of MLIR (`mlirError?`). -/
def unmetError? (f : Name) : Option CheckError :=
  if f.startsWith unmetMark then some (.violatedConstraint .unknown (f.drop unmetMark.length).toString)
  else if f.startsWith unprovenMark then some (.unprovenConstraint (f.drop unprovenMark.length).toString) else mlirError? f

/-- The signature of the function `f` that a program imports that a call
which does not fit is held against; none when `f` has several declarations.
The parameters that take only values of some types have a type that no value
has. The count that a turn of bits takes in brackets is its second one. -/
def mathSig (f : Name) : Option Signature :=
  match f with
  | "sqrt" | "floor" | "ceil" | "trunc" | "isnan" | "isinf" | "isfinite" | "modf" | "frexp"
  | "log" | "sin" | "cos"
  | "assert_true" | "assert_false" => some (numbers 1)
  | "copysign" | "nextafter" | "remainder" | "align_up" | "align_down" | "ldexp" | "assert_not_equal" => some (numbers 2)
  | "isclose" => some (readingSig ([number, number] ++ closeness) .bool)
  | "assert_almost_equal" => some (readingSig ([number, number, .string] ++ closeness) .noneType)
  | "fma" | "clamp" => some (numbers 3)
  | "factorial" => some (readingSig [.int] .int)
  | "comb" | "perm" => some (readingSig [.int, .int] .int)
  | "sleep" => none
  | "prefetch" => some (readingSig [.struct "Pointer"] .noneType)
  | "unsafe_memcpy" | "unsafe_memmove" | "unsafe_memcmp" => some (readingSig [.struct "Pointer", .struct "Pointer", .int] .int)
  | "unsafe_memset" => some (readingSig [.struct "Pointer", .num (.int .uint8), .int] .noneType)
  | "unsafe_destroy_n" => some (readingSig [.struct "Pointer", .int] .noneType)
  | "forget_deinit" => some (readingSig [.struct "Movable"] .noneType)
  | "__hash__" => some ⟨none, [⟨.mutable, "hasher", .struct anyHasherName⟩], .noneType, none, false⟩
  | "write_to" | "write_repr_to" => some ⟨none, [⟨.mutable, "writer", .struct writerName⟩], .noneType, none, false⟩
  | "unsafe_alloc" => some (readingSig [] .noneType)
  | "rotate_bits_left" | "rotate_bits_right" => some (numbers 2)
  | f =>
    if knownPairFunctions.contains f then some (numbers 2)
    else if knownMath.contains f || bitFunctions.contains f then some (numbers 1) else systemFunctionSig f
where
  /-- The type of a parameter that takes only numbers of some types. -/
  number : Ty := .struct "SIMD"
  /-- The types of the tolerances, and of whether two NaNs are close. -/
  closeness : List Ty := [.num (.float .float64), .num (.float .float64), .bool]
  /-- The signature of a function of `n` values of such types. -/
  numbers (n : Nat) : Signature := readingSig (List.replicate n number) .int

/-- The signature that a call of the prelude's function `f` is held against
when no instance of it takes the arguments: each parameter that takes only
the values of some types has a type that no value has. -/
def unfitSig (f : Name) : Option Signature :=
  match f with
  | "abs" => some ⟨none, [⟨.read, "value", .struct "Absable"⟩], .int, none, false⟩
  | "divmod" => some ⟨none, [⟨.read, "numerator", .struct "SIMD"⟩, ⟨.read, "denominator", .struct "SIMD"⟩], .int, none, false⟩
  | "swap" => some ⟨none, [⟨.mutable, "lhs", .struct "Movable"⟩, ⟨.mutable, "rhs", .struct "Movable"⟩], .noneType, none, false⟩
  | "deinit" => some ⟨none, [⟨.owned, "value", .struct "Deinitable"⟩], .noneType, none, false⟩
  | "chr" => some ⟨none, [⟨.read, "c", .int⟩], .string, none, false⟩
  | "hash" => some hashFunSig
  | "dealloc" => some ⟨none, [⟨.owned, "allocation", .struct allocationOwner⟩], .noneType, none, false⟩
  | "count" => some ⟨none, [⟨.read, "start", .int⟩, ⟨.read, "step", .int⟩], .int, none, false⟩
  | "repeat" => some ⟨none, [⟨.read, "element", .struct "Copyable"⟩, ⟨.read, "times", .int⟩], .int, none, false⟩
  | f => if f.startsWith misfitMark then mathSig (f.drop misfitMark.length).toString else none

end MojoGrimoire.Check
