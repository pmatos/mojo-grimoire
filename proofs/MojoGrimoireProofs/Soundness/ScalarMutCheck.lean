import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.ElaborationCallOrder
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Check.RefPassing

/-!
A `mut` argument is a variable, located at the whole variable it
reaches. Other locations can be interspersed, since a `read` parameter
can borrow an existing struct or one of its fields. Exclusivity still
requires distinct roots for the mutable arguments (`ScalarExclusive`).
Only the variables passed `mut` count as changes, each recorded on the
variable it reaches. Every reference bound with `ref` in the frame
points into a whole variable, so recording a change invalidates nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- At a call, each reference names one whole variable. Other bindings,
including a receiver under construction, are never resolved as references. -/
def CallShape (a : Access) : Prop :=
  (∀ os m sub tmp, a ≠ .alias os m sub tmp) ∨ ∃ y m sub, a = .alias [.var y] m sub false

/-- In an ordinary frame the local classification identifies each
borrowed struct. During construction each forwarded place supplies its
own read-only root, and no field goes directly to a mutable parameter. -/
structure CallVars (prog : Program) (P : List (Name × Ty)) (vars : List VarState)
    (args : List Expr) (params : List Param) : Prop where
  shape : ∀ v ∈ vars, CallShape v.access
  varOrigins : RefFacts.VarOrigins vars
  fields : ∀ a prm, (a, prm) ∈ args.zip params → ReadOnlyRoot P vars a ∨
    opArg prog P a = true ∧ (prm.conv = .mutable → ∀ q f, a ≠ .place (.field q f))

theorem LocalVars.calls {L R P vars prog args params} (locals : LocalVars L R P vars) :
    CallVars prog P vars args params :=
  ⟨fun _ mem => (locals.shape mem).imp_left ScalarAccess.notAlias, locals.varOrigins,
    fun _ _ _ => .inl locals.readOnlyRoot⟩

/-- Among variables of such shapes, one that is not known to be no
reference is a reference into a whole variable. -/
theorem CallShape.aliasOf {vars : List VarState} {x : Name} (shapes : ∀ v ∈ vars, CallShape v.access)
    (plain : ¬ ScalarCheck.PlainVar vars x) :
    ∃ v, vars.find? (·.name == x) = some v ∧ ∃ y m sub, v.access = .alias [.var y] m sub false := by
  obtain ⟨v, found, notPlain⟩ : ∃ v, vars.find? (·.name == x) = some v ∧ ¬ (∀ os m sub tmp, v.access ≠ .alias os m sub tmp) :=
    Classical.byContradiction fun none => plain fun v seen =>
      Classical.byContradiction fun notPlain => none ⟨v, seen, notPlain⟩
  rcases shapes v (List.mem_of_find?_eq_some found) with access | ⟨y, m, sub, access⟩
  · exact absurd access notPlain
  · exact ⟨v, found, y, m, sub, access⟩

namespace ScalarCheck

/-- A variable that is no reference bound with `ref` is the one place it
may be. -/
theorem resolveScalar {vars : List VarState} {x : Name} (plain : PlainVar vars x) :
    resolvePlace vars (.var x) = [.var x] := by
  apply Check.RefFacts.resolvePlace_plain
  intro v found
  have direct := plain v found
  cases h : v.access <;> simp
  exact direct _ _ _ _ h

/-- The location a variable passed `mut` is: the variable it reaches in
`vars`, whole. -/
def mutLoc (vars : List VarState) (x : Name) : PassedLoc :=
  { conv := .mutable, place := .var x, places := [.var (varRoot vars x)],
    shapes := [some (varRoot vars x, [])] }

/-- Each `mut` parameter receives a variable. -/
def PassedShapes (args : List Expr) (params : List Param) : Prop :=
  ∀ a prm, (a, prm) ∈ args.zip params →
    prm.conv = .mutable → ∃ x, a = .place (.var x)

theorem PassedShapes.tail {a : Expr} {args : List Expr} {prm : Param} {params : List Param}
    (h : PassedShapes (a :: args) (prm :: params)) : PassedShapes args params :=
  fun b q mem => h b q (by simp [mem])

theorem PassedShapes.head {a : Expr} {args : List Expr} {prm : Param} {params : List Param}
    (h : PassedShapes (a :: args) (prm :: params)) :
    prm.conv = .mutable → ∃ x, a = .place (.var x) :=
  h a prm (by simp)

/-- A read-only check reads the state. -/
theorem ofReadOnly {α : Type} {x : CheckM α} {s : Check.State}
    (ro : ∀ s out v, StateT.run x s = .ok (v, out) → out = s) :
    CheckReads x s (fun _ => True) := by
  intro c a s' h
  have eq : s' = {s with changes := c} := ro {s with changes := c} s' a h
  exact ⟨by rw [eq], trivial⟩

end ScalarCheck

end MojoGrimoire.Soundness
