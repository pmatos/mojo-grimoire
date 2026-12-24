import MojoGrimoire.Comptime.PrintedName
import MojoGrimoire.Comptime.VectorTypes

/-!
What compile-time code asks of a type: whether it conforms to a trait,
whether it is another type, and whether a `DType` is another one. Where only
a declaration is checked, the answer for a parameter is a `Bool` that is not
known, always the same one for the same question
(`tests/sweep/comptime-if/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- `conforms_to(t, K)` for the traits `ks`, joined by `&`. For a type parameter
whose bounds do not give the trait it is not known. -/
def conforms (t : Ty) (ks : List Name) : M Expr := do
  let parts ← ks.mapM fun k => do
    let st ← get
    let a := match t with
      | .struct a => if isArchetype st.out a then a else ""
      | _ => ""
    if a.isEmpty || (meetsBound st.out t k && !st.widened.contains (a, k)) then return .bool (meetsBound st.out t k)
    let key := s!"conforms_to({a}, {k})"
    unless st.conforms.any (·.1 == key) do set { st with conforms := (key, a, k) :: st.conforms }
    symbolFor (.other key) .bool
  match parts with
  | [] => pure (.bool true)
  | p :: ps => pure (ps.foldl (.binary .and) p)

/-- `t == u` for two types, or `t != u` when `equal` does not hold. For a type
parameter it is not known, unless both are the same. -/
def sameType (t u : Ty) (equal : Bool) : M Expr := do
  let st ← get
  let unknown (t : Ty) : Bool := (Ty.structNames t).any (isArchetype st.out)
  if t == u || !(unknown t || unknown u) then return .bool ((t == u) == equal)
  let (a, b) := (Print.tyText t, Print.tyText u)
  let e ← symbolFor (.other (if a ≤ b then s!"{a} is {b}" else s!"{b} is {a}")) .bool
  pure (if equal then e else .unary .not e)

/-- `a == b` for two values of `DType`, or `a != b` when `equal` does not hold.
For a parameter it is not known, unless both are the same. One of them must
be more than `.int8`. -/
def sameDType? (r : Reader) (sc : Scope) (a b : Expr) (equal : Bool) : M (Option Expr) := do
  let short (e : Expr) : Bool := e matches .call .. && (dtypeName? e).isSome
  if short a && short b then return none
  let some x ← (if short a then pure (some (.bool true)) else dtypeOf? r sc a) | pure none
  let some y ← dtypeOf? r sc b | pure none
  let some x ← (if short a then dtypeOf? r sc a else pure (some x)) | pure none
  let (a, b) := ((norm (fun _ => none) false x).key, (norm (fun _ => none) false y).key)
  if a == b || !(a.contains '$' || b.contains '$') then return some (.bool ((a == b) == equal))
  let e ← symbolFor (.other (if a ≤ b then s!"{a} is {b}" else s!"{b} is {a}")) .bool
  pure (some (if equal then e else .unary .not e))

end MojoGrimoire.Comptime
