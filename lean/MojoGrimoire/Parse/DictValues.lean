import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.OptionalValues
import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.Overloads

/-!
Dictionary literals (#1770).

Where a type of dictionaries is expected, each key and each value of a
literal takes its type. Elsewhere the first pair alone gives the types.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The types of the keys and of the values of the dictionaries of the type
`t`, if the program declares it. -/
def dictTypes? (prog : Program) (t : Ty) : Option (Ty × Ty) := do
  guard (isDictTy t)
  let .list (.struct entry) ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  let sd ← findStruct prog entry
  pure (← sd.fields.lookup "key", ← sd.fields.lookup "value")

/-- Whether the inferred values `rs` fit the types `ts` in order: each has
that type, or becomes a value of it as an argument does. -/
def TyEnv.fitAll (prog : Program) (env : TyEnv) (ts : List Ty) (rs : List (Expr × Option Ty)) : Bool :=
  (ts.zip rs).all fun (t, e, u) =>
    u == some t || (argConversions (env.resArg prog e u) ⟨.owned, "x", t⟩).isSome

/-- The dictionary literal with the `n` keys and `n` values that `elements`
gives, inferred where the types it takes are expected of them, where the
type `exp` is expected of the literal. One that does not fit them leaves the
literal with no type. -/
def dictLiteral (prog : Program) (env : TyEnv) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let types : Option (Ty × Ty) := (dictTypes? prog exp).orElse fun _ => do
    guard (exp == .unknown)
    let es := elements []
    let own (r : Expr × Option Ty) := (materialized r.1 r.2).filter (· != Ty.unknown)
    pure (← es[0]?.bind own, ← es[n]?.bind own)
  let expected := fun (k, v) => List.replicate n k ++ List.replicate n v
  match types.filter fun ts => keyTy prog ts.1 && copyingOf prog ts.1 != .none && copyingOf prog ts.2 != .none && env.fitAll prog (expected ts) (elements (expected ts)) with
  | some (k, v) =>
    let t := Ty.struct (appliedName "Dict" [Print.tyText k, Print.tyText v])
    let es := (elements (expected (k, v))).map fun r => eagerValue prog r.1
    (.call (methodCallee (typeName t) literalMethod) [.list (.list k) (es.take n), .list (.list v) (es.drop n)],
      some t)
  | none => (.call dictCall ((elements []).map Prod.fst), none)

/-- Empty braces where the type `exp` is expected: a value of that type, made
as a call of it with no argument is, a dictionary or another struct. Where
no type is expected they have none, as an empty list has. -/
def emptyBraces (prog : Program) (exp : Ty) : Expr × Option Ty :=
  match exp with
  | .num t => (.num (.ofInt t 0), some exp)
  | .struct s => if (findStruct prog s).isSome && (isDictTy exp || !isAppliedName s) then (.call s [], some exp) else (.list .unknown [], none)
  | _ => (.list .unknown [], none)

/-- What the callee `f` of a literal in braces stands for, with `n` arguments
that `elements` gives, where the type `exp` is expected, if it is one. An
argument that a request for memory names keeps its name (`layoutValue`). -/
def bracesValue (prog : Program) (env : TyEnv) (f : Name) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) :=
  if (keywordName? f).isSome then (elements [exp]).head?.map fun (e, t) => (.call f [e], t)
  else if f == layoutCall then
    if (ownedBy? prog layoutOwner exp).isSome then some (layoutValue exp (elements (List.replicate n .int))) else none
  else if f != dictCall then none
  else some (if n == 0 then emptyBraces prog exp else dictLiteral prog env exp (n / 2) elements)

/-- The value that `T(e₁, …, eₙ)` makes when `t` is a type of tuples, of
optional values or of the library (`libraryInit`). Its arguments are
inferred with the types that they are expected to have by `typed`, or for
parameters by `passed`. -/
def appliedCreation (prog : Program) (t : Ty) (n : Nat) (typed : List Ty → List (Expr × Option Ty))
    (passed : List Param → List Expr) : Option (Expr × Option Ty) :=
  if (ownedBy? prog layoutOwner t).isSome then some (layoutValue t (typed (List.replicate n .int))) else
  if let some us := tupleTypes? prog t then some (tupleCreation prog t us (typed us)) else
  if let some u := heldTy? prog t then
    some (optionalCreation t u n fun u => typed (List.replicate n u))
  else (libraryInit prog t).map fun ps => (.call (typeName t) (passed ps), some t)

end MojoGrimoire.Parse
