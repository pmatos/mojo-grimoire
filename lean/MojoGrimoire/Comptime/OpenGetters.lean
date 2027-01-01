import MojoGrimoire.Comptime.Choice

/-!
Which subscripts and attributes a method with parameters in brackets answers,
in a program with compile-time code (#2047): `q[i]` is `q.__getitem__(i)` and
`q.x` is `q.__getattr__("x")`, whose arguments give the parameters.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A part of a value that a method reads or writes, with the struct of the
value, the value's place and the arguments of the method before a new value. -/
structure OpenPart where
  struct : Name
  owner : Place
  named : Bool
  args : List Expr
  /-- Whether the types may have to choose among declarations: several have no brackets, or none has. -/
  byTypes : Bool := false

/-- The method that reads the part, or that writes it. -/
def OpenPart.method (p : OpenPart) (writes : Bool) : Name :=
  match p.named, writes with
  | false, false => "__getitem__"
  | false, true => "__setitem__"
  | true, false => "__getattr__"
  | true, true => "__setattr__"

/-- The part of a value that the place `p` names, when a declaration of the
method that reads it, or writes it (`writes`), has parameters in brackets, or one of several has a
`where` that does not hold. A member that the struct has is none. -/
def openPart? (r : Reader) (sc : Scope) (p : Place) (writes : Bool := false) : M (Option OpenPart) := do
  let some (q, name, args) := (match p with
    | .index q i => some (q, none, (indices? i).getD [i])
    | .field q x => some (q, some x, [.str x])
    | _ => none) | return none
  let part : OpenPart := { struct := "", owner := q, named := name.isSome, args }
  let m := part.method writes
  if !(← isOpenMethod m) then return none
  match ← r.known sc q with
  | none | some .dynamic | some (.held _) => pure ()
  | some _ => return none
  let q ← r.place sc q
  let some (.struct x) ← typeOf sc (.place q) | return none
  let some (s, _) := (← get).structs.lookup x | return none
  let some sd ← instanceDecl? x s | return none
  let source := (← get).source
  let st ← get
  let declared := (sd.methods.filter (·.name == m)).zipIdx.filter fun (_, k) => !st.hides (s ++ "." ++ overloadName m k)
  -- Of several, one whose `where` does not hold takes no arguments, and the error is that none fits.
  let lacking := declared.length > 1 && st.missing.any fun (y, n, e) => y == x && n == m && e matches .violatedConstraint ..
  let sigs := declared.map fun (_, k) => (signature? source (signatureKey (some s) m k)).getD {}
  let closed := sigs.all (·.params.isEmpty)
  if closed && !lacking then return none
  if name.any fun k => (sd.fields.lookup k).isSome || sd.methods.any (·.name == k) then return none
  return some { part with struct := x, owner := q, byTypes := closed || sigs.countP (·.params.isEmpty) > 1 }

end MojoGrimoire.Comptime
