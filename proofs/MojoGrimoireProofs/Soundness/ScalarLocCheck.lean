import MojoGrimoireProofs.Check.ChangeRecords
import MojoGrimoireProofs.Check.LocationReads
import MojoGrimoireProofs.Soundness.ArgumentReads
import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.RefPassing

/-!
Where the arguments of a scalar call are, as the checker computes it for a
`mut` parameter: the variable that a place starts from, resolved through no
reference. `Soundness/ScalarMutCheck.lean` checks the arguments with it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- At a call, each reference names one whole variable. Other bindings,
including a receiver under construction, are never resolved as references. -/
def CallShape (a : Access) : Prop :=
  (∀ os ss m tmp, a ≠ .alias os ss m tmp) ∨ ∃ y ss m, a = .alias [.var y] ss m false

/-- In an ordinary frame the local classification identifies each
borrowed struct. During construction each forwarded place supplies its
own read-only root, and no field goes directly to a mutable parameter. A
variable that the table names has the type that the table gives. -/
structure CallVars (prog : Program) (P : List (Name × Ty)) (vars : List VarState)
    (args : List Expr) (params : List Param) : Prop where
  shape : ∀ v ∈ vars, CallShape v.access
  varOrigins : RefFacts.VarOrigins vars
  fields : ∀ a prm, (a, prm) ∈ args.zip params → ReadOnlyRoot P vars a ∨
    opArg prog P a = true ∧ (prm.conv = .mutable → ∀ q f, a ≠ .place (.field q f))
  roots : ∀ x t v, P.lookup x = some t → vars.find? (·.name == x) = some v → v.ty = t

theorem LocalVars.calls {L R P vars prog args params} (locals : LocalVars L R P vars) :
    CallVars prog P vars args params :=
  ⟨fun _ mem => (locals.shape mem).imp_left ScalarAccess.notAlias, locals.varOrigins,
    fun _ _ _ => .inl locals.readOnlyRoot, fun x _ v named found => by
      have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      exact (locals.struct (List.mem_of_find?_eq_some found) (by rwa [name])).1⟩

/-- Among variables of such shapes, one that is not known to be no
reference is a reference into a whole variable. -/
theorem CallShape.aliasOf {vars : List VarState} {x : Name} (shapes : ∀ v ∈ vars, CallShape v.access)
    (plain : ¬ ScalarCheck.PlainVar vars x) :
    ∃ v, vars.find? (·.name == x) = some v ∧ ∃ y ss m, v.access = .alias [.var y] ss m false := by
  obtain ⟨v, found, notPlain⟩ : ∃ v, vars.find? (·.name == x) = some v ∧ ¬ (∀ os ss m tmp, v.access ≠ .alias os ss m tmp) :=
    Classical.byContradiction fun none => plain fun v seen =>
      Classical.byContradiction fun notPlain => none ⟨v, seen, notPlain⟩
  rcases shapes v (List.mem_of_find?_eq_some found) with access | ⟨y, m, ss, access⟩
  · exact absurd access notPlain
  · exact ⟨v, found, y, m, ss, access⟩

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

/-- Recording a change of a scalar variable adds its shape to the
changes and changes nothing else, when every reference in scope points
into a whole variable. -/
theorem recordScalar {prog : Program} {s : Check.State} {x : Name}
    (whole : Check.RefFacts.VarOrigins s.vars) (plain : PlainVar s.vars x) :
    (changePlace prog (.var x)).run s = .ok ((), {s with changes := s.changes.push (x, [])}) := by
  have get : (MonadState.get : CheckM Check.State).run s = .ok (s, s) := rfl
  refine Check.RefFacts.changePlace_shape ?_ (Check.RefFacts.invalidatedBy_varOrigins (x, []) whole)
  unfold placeShapes
  rw [Check.shapeOf_var, pure_bind]
  dsimp only
  rw [Check.TypeCleanup.bind_value get, splitPlace_var]
  split
  · next found => exact absurd rfl (plain _ found _ _ _ _)
  · rfl

/-- Recording a change of a scalar variable only reads the frame. -/
theorem changePlaceReads (prog : Program) (s : Check.State) (x : Name)
    (whole : Check.RefFacts.VarOrigins s.vars) (plain : PlainVar s.vars x) :
    CheckReads (changePlace prog (.var x)) s (fun _ => True) := by
  intro c a s' ok
  rw [recordScalar (s := {s with changes := c}) whole plain] at ok
  cases ok
  exact ⟨rfl, trivial⟩

/-- Recording a change of a variable of the fragment, no reference or a
reference into a whole variable, only reads the frame. -/
theorem changeVarReads (prog : Program) (s : Check.State) (x : Name)
    (shapes : ∀ v ∈ s.vars, CallShape v.access) (whole : Check.RefFacts.VarOrigins s.vars) :
    CheckReads (changePlace prog (.var x)) s (fun _ => True) := by
  by_cases plain : PlainVar s.vars x
  · exact changePlaceReads prog s x whole plain
  · intro c a s' ok
    obtain ⟨v, found, y, m, ss, access⟩ := CallShape.aliasOf shapes plain
    rw [Check.RefFacts.changePlace_refVar (s := {s with changes := c}) prog found access whole] at ok
    cases ok
    exact ⟨rfl, trivial⟩

/-- In a program of the fragment, an argument that is no place is located
nowhere: at most a call that a local hides, which is not passed on
mutably. -/
theorem scalarLocOfGet {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    {e : Expr} (h : opArg prog P e = true) (notPlace : ∀ p, e ≠ .place p) (mutableOf : Place → CheckM Bool) :
    CheckReads (do locOfAs prog (← get).strictOrigins e mutableOf) s
      (fun r => r = none ∨ r = some ([], false)) := by
  apply CheckReads.bindGet
  intro _
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, rfl⟩ | ⟨f, args, rfl, callee, -⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩
  · rw [Check.locOfAs_int]; exact CheckReads.pure _ (.inl rfl)
  · rw [Check.locOfAs_bool]; exact CheckReads.pure _ (.inl rfl)
  · exact absurd rfl (notPlace p)
  · rw [Check.locOfAs_call prog _ f args _ fun sig ok => fragment.noOrigins f sig (opArg_ordinary h) (opArg_named h) ok]
    apply CheckReads.bind (findVarReads f s)
    intro r _
    split
    · exact CheckReads.pure _ (.inr rfl)
    · exact CheckReads.pure _ (.inl rfl)
  · rw [Check.locOfAs_unary]; exact CheckReads.pure _ (.inl rfl)
  · rw [Check.locOfAs_binary]; exact CheckReads.pure _ (.inl rfl)

/-- Such an argument is so located as a borrow of it finds. -/
theorem scalarLocOf {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    {e : Expr} (h : opArg prog P e = true) (notPlace : ∀ p, e ≠ .place p) :
    CheckReads (locOf prog e) s (fun r => r = none ∨ r = some ([], false)) := by
  rw [Check.locOf_eq]
  exact scalarLocOfGet fragment h notPlace _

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

/-- An argument that is no place adds no location of its own. -/
theorem nonPlaceLoc {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    {a : Expr} (h : opArg prog P a = true) (notPlace : ∀ p, a ≠ .place p) (prm : Param)
    (rest : List PassedLoc) :
    CheckReads (do
      let some (o :: os, changes) ← locOf prog a | pure rest
      let shapes ← (o :: os).mapM (placeShape prog)
      pure ({ conv := viewConv prm changes, place := o, places := o :: os, shapes,
              misfit := viewMisfit prm changes } :: rest)) s (· = rest) := by
  apply CheckReads.bind (scalarLocOf fragment h notPlace)
  rintro _ (rfl | rfl) <;> exact CheckReads.pure _ rfl

/-- Deciding whether a place is the element of an `Int` reads the state. -/
theorem intElemBoolReads (prog : Program) (p : Place) (s : Check.State) :
    CheckReads (intElemBool prog p) s (fun _ => True) :=
  CheckReads.ofReadOnly (Check.CallInput.intElemBool_preserves prog p) s

/-- Doing a check of every member that reads the state reads the state. -/
theorem _root_.MojoGrimoire.Soundness.CheckReads.forM {α : Type} {f : α → CheckM Unit} {s : Check.State} (each : ∀ a, CheckReads (f a) s (fun _ => True)) :
    ∀ xs : List α, CheckReads (xs.forM f) s (fun _ => True)
  | [] => CheckReads.pure _ trivial
  | x :: xs => CheckReads.bind (each x) fun _ _ => CheckReads.forM each xs

end ScalarCheck

end MojoGrimoire.Soundness
