import MojoGrimoire.Core.Library
import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Core.Vector

/-!
The calls that hash a value (#1770), which no program can write: they start
the state of a hasher, take a number, a `Bool` or a string into it, and give
the hash.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee that takes a value of the type `t` into a hasher's state. -/
def hashCall (t : Ty) : Option Name :=
  match t with
  | .num t => some ("$hash$" ++ t.key)
  | .bool => some "$hash$Bool"
  | .string => some "$hash$String"
  | t => t.lanes?.map fun v => "$hash$lanes$" ++ v.key

/-- The callee that takes the bytes of a view into a hasher's state, as its
method `update` does (#2056). -/
def hashBytes : Name := "$hash$Bytes"

/-- The type whose values the callee `f` takes into a hasher's state
(`hashCall`). -/
def hashedTy? (f : Name) : Option Ty :=
  match f.splitOn "$" with
  | ["", "hash", "lanes", k] => (VectorTy.ofKey? k).map (·.ty)
  | ["", "hash", "Bool"] => some .bool
  | ["", "hash", "String"] => some .string
  | ["", "hash", "Bytes"] => some byteSpan
  | ["", "hash", k] => (NumTy.ofKey? k).map .num
  | _ => none

/-- The parameters of a call that takes a value of the type `t` into a
hasher. -/
def hashParams (t : Ty) : List Param :=
  [⟨.mutable, "self", .struct hasherName⟩, ⟨.read, "value", t⟩]

/-- The signature of a call that reads arguments of the types `ts` and gives
an `r`. -/
def readingSig (ts : List Ty) (r : Ty) : Signature :=
  ⟨none, ts.zipIdx.map fun (t, k) => ⟨.read, "a" ++ toString k, t⟩, r, none, false⟩

/-- The signature of the prelude's `hash` for a call that inference did not
type (`MojoGrimoire.Parse.hashConversion`): it takes one argument, whose
type has no hash. -/
def hashFunSig : Signature := ⟨none, [⟨.read, "hashable", .struct "Hashable"⟩], .num (.int .uint64), none, false⟩

/-- The signature of the callee `f` when it is a call on a hasher. -/
def hashSig (f : Name) : Option Signature :=
  if !f.startsWith "$hash" then none else
  if f == "$hashStart" then some (readingSig [] .int)
  else if f == "$hashDone" then some (readingSig [.int] .int)
  else (hashedTy? f).map fun t => ⟨none, hashParams t, .noneType, none, false⟩

end MojoGrimoire.Check
