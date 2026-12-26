import MojoGrimoire.Core.AnyTrait
import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Core.Vector

/-!
The calls that hash a value (#1770), which no program can write: they start
the state of a hasher, take a number, a `Bool` or a string into it, and give
the hash. Those that take a value also take any hasher (#2056), whose own methods
then run.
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

/-- The callee that takes a vector of the type `v` into a hasher's state as it is, with
the method `_update_with_simd` (#1813). -/
def hashLanes (v : VectorTy) : Name := "$hash$simd$" ++ v.key

/-- The callee that takes a number of the type `t` into a hasher's state as it is,
with the method `_update_with_simd` (#2056). What a number gives with `hashCall` is
its value, or for one of a floating-point type its bits. -/
def hashNumber (t : NumTy) : Name := "$hash$simd$" ++ t.key

/-- Whether the callee `f` takes a number or a vector as it is (`hashNumber`, `hashLanes`). -/
def rawHash (f : Name) : Bool := f.startsWith "$hash$simd$"

/-- The type of the number that a hash gives for one of the type `t`: the unsigned integer
of its width, for a floating-point type. -/
def hashedTy (t : NumTy) : NumTy :=
  if !t.isFloat then t else
  ((IntKind.all.find? fun k => !k.signed && some k.width == t.bits? && k != .uint).map .int).getD t

/-- The callee that gives the hash of what any hasher has taken, its `finish`. -/
def hashFinish : Name := "$hashFinish"

/-- The hidden method of a program's hasher that passes a number of the type `t` to
its `_update_with_simd`, whose parameters in brackets the type gives. -/
def takeNumber (t : NumTy) : Name := "$take$" ++ t.dtypeName

/-- The hidden method of a program's hasher that passes a vector of the type `v` to its
`_update_with_simd`. -/
def takeLanes (v : VectorTy) : Name := "$take$" ++ v.key

/-- The hidden method of a program's hasher that passes bytes to its `update`. -/
def takeBytes : Name := "$takeBytes"

/-- The hidden method of a program's hasher that calls its `finish`. -/
def takeHash : Name := "$takeHash"

/-- The type whose values the callee `f` takes into a hasher's state
(`hashCall`). -/
def hashedTy? (f : Name) : Option Ty :=
  match f.splitOn "$" with
  | ["", "hash", "lanes", k] => (VectorTy.ofKey? k).map (·.ty)
  | ["", "hash", "Bool"] => some .bool
  | ["", "hash", "String"] => some .string
  | ["", "hash", "Bytes"] => some byteSpan
  | ["", "hash", "simd", k] => (NumTy.ofKey? k).map .num <|> (VectorTy.ofKey? k).map (·.ty)
  | ["", "hash", k] => (NumTy.ofKey? k).map .num
  | _ => none

/-- The parameters of a call that takes a value of the type `t` into a
hasher. -/
def hashParams (t : Ty) : List Param :=
  [⟨.mutable, "self", .struct anyHasherName⟩, ⟨.read, "value", t⟩]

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
  else if f == hashFinish then some (readingSig [.struct anyHasherName] (.num (.int .uint64)))
  else (hashedTy? f).map fun t => ⟨none, hashParams t, .noneType, none, false⟩

end MojoGrimoire.Check
