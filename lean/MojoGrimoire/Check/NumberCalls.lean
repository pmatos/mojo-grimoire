import MojoGrimoire.Core.NumberFunctions
import MojoGrimoire.Check.HashCalls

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

/-- The names of the functions of numbers: a whole number near a value, the
digits of an integer in a base, a power by a modulus and whether there is
one. -/
def numberFunctions : List Name := wholeFunctions.map (·.1) ++ ["digits", "powmod", "haspowmod"]

/-- The signature of the callee `f` when it is a function of numbers. -/
def numberSig (f : Name) : Option Signature := do
  let (g, t) ← numberCall? f
  if let some sig := codepointSig g (.num t) then return sig
  guard (numberFunctions.contains g)
  let t := Ty.num t
  match g with
  | "digits" => some (readingSig [t, .int] .string)
  | "powmod" => some (readingSig [t, t, t] t)
  | "haspowmod" => some (readingSig [t, t, t] .bool)
  | _ => some (readingSig [t] t)

/-- The signature that a call of the prelude's function `f` is held against
when no instance of it takes the arguments: each parameter that takes only
the values of some types has a type that no value has. -/
def unfitSig (f : Name) : Option Signature :=
  match f with
  | "abs" => some ⟨none, [⟨.read, "value", .struct "Absable"⟩], .int, none, false⟩
  | "divmod" => some ⟨none, [⟨.read, "numerator", .struct "SIMD"⟩, ⟨.read, "denominator", .struct "SIMD"⟩], .int, none, false⟩
  | "swap" => some ⟨none, [⟨.mutable, "lhs", .struct "Movable"⟩, ⟨.mutable, "rhs", .struct "Movable"⟩], .noneType, none, false⟩
  | "chr" => some ⟨none, [⟨.read, "c", .int⟩], .string, none, false⟩
  | "hash" => some hashFunSig
  | _ => none

end MojoGrimoire.Check
