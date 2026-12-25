import MojoGrimoireProofs.Soundness.StructReadCheck
import MojoGrimoireProofs.Soundness.PassedReads
import MojoGrimoireProofs.Soundness.StructGrammar
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Check.CallCases

/-!
The check of a field read `p.f` of a borrowed struct parameter where an
argument goes. The checker finds the parameter in the frame, types the
place by the struct declarations and reads it, changing nothing; the
place has no element of an `Int` and no index. A `read` parameter cannot
change, so the check rejects the field passed to a `mut` parameter.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The variable a place of fields starts from is its root. -/
theorem placeRoot_of_fieldSteps {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → placeRoot p = some x
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    rw [path.1]; rfl
  | .field q _, _, path => by
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp only [placeRoot]
    exact placeRoot_of_fieldSteps (p := q) hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- The shape of a place of fields has its variable and no element of an
`Int`. -/
theorem shapeOf_fields (prog : Program) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → let fs := (splitPlace p).2.map ShapeStep.field
      shapeOf prog p = pure (x, fs) ∧ fs.contains .intElem = false
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    obtain ⟨rfl, -⟩ := path
    rw [Check.splitPlace_var, Check.shapeOf_var]
    exact ⟨rfl, rfl⟩
  | .field q f, _, path => by
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    obtain ⟨h, no⟩ := shapeOf_fields prog hq
    simp only [Check.splitPlace_field, (splitPlace_fields hq).2, Bool.false_eq_true, ite_false,
      List.map_append, List.map_cons, List.map_nil, Check.shapeOf_field, h, pure_bind, List.contains_append, no]
    exact ⟨by first | trivial | rfl, rfl⟩
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Looking up a variable finds the innermost one of its name. -/
theorem lookupFound (x : Name) (s : Check.State) :
    CheckReads (Check.lookup x) s (fun v => s.vars.find? (·.name == x) = some v) := by
  intro c a s' ok
  rw [Check.lookup_run] at ok
  split at ok
  · rename_i v h
    cases ok
    exact ⟨rfl, h⟩
  · cases ok

/-- Typing a place of fields succeeds only when its variable is in the
frame. -/
theorem placeTyFound (prog : Program) (s : Check.State) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) →
      CheckReads (Check.placeTy prog p) s (fun _ => ∃ v, s.vars.find? (·.name == x) = some v)
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    obtain ⟨rfl, -⟩ := path
    rw [Check.placeTy_var]
    exact CheckReads.bind (lookupFound _ s) fun v h => CheckReads.pure _ ⟨v, h⟩
  | .field q _, _, path => by
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    rw [Check.placeTy_field]
    apply CheckReads.bind (CheckReads.ofReadOnly (fun st a st' ok => ?_) s)
    · intro _ _
      exact CheckReads.bind (placeTyFound prog s hq) fun _ h => (CheckReads.lift s _).weaken fun _ _ => h
    · rw [rejectLackedMember_run] at ok
      split at ok
      · split at ok <;> cases ok
        rfl
      · cases ok
        rfl
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- A path of fields leads from a type without pointers to one. -/
theorem pathTy_plain {prog : Program} {t u : Ty} : ∀ {p : Place}, pathTy prog t p = some u →
    holdsPointer t = false → holdsPointer u = false
  | .var _, typed, plain => by
    simp only [pathTy, Option.some.injEq] at typed
    exact typed ▸ plain
  | .field _ _, typed, _ => by
    obtain ⟨_, _, _, _, declared, -⟩ := pathTy_field typed
    exact (declaredTy_some.mp declared).2
  | .index .., typed, _ | .transferred _, typed, _ | .deref .., typed, _ => by simp [pathTy] at typed

/-- A place of fields holds no pointer when its path leads to a type without pointers. -/
theorem plainFields {prog : Program} {s : Check.State} {p : Place} {x : Name} {steps : List Step}
    (path : fieldSteps p = some (x, steps))
    (typed : ∀ v, s.vars.find? (·.name == x) = some v → ∃ u, pathTy prog v.ty p = some u ∧ holdsPointer u = false) :
    ScalarCheck.PlainPlace prog s p := by
  refine ⟨checkIndicesFields prog s path, ?_⟩
  cases found : s.vars.find? (·.name == x) with
  | none => exact (placeTyFound prog s path).weaken fun _ ⟨v, hv⟩ => by rw [found] at hv; cases hv
  | some v =>
    obtain ⟨u, leads, plain⟩ := typed v found
    exact CheckReads.ofRun (fun c => placeTy_fields (s := {s with changes := c}) found p steps u path leads) plain

/-- The parameter table and this operand's root variable agree on
the declared struct type, and its convention permits the intended use.
Other roots may include a receiver still under construction. -/
def StructParamRoot (access : Access → Prop) (P : List (Name × Ty)) (vars : List VarState) (a : Expr) : Prop :=
  ∀ (p : Place) x t v, a = .place p → placeRoot p = some x → P.lookup x = some t →
    vars.find? (·.name == x) = some v → v.ty = t ∧ access v.access ∧ ∃ S, v.ty = .struct S

abbrev ReadOnlyRoot := StructParamRoot (· = .readOnly)

abbrev ReadableRoot := StructParamRoot (fun a => a = .readOnly ∨ a = .mutable)

theorem LocalVars.readOnlyRoot {L R P vars a} (locals : LocalVars L R P vars) :
    ReadOnlyRoot P vars a := by
  intro _ x _ v _ _ named found
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  exact locals.struct (List.mem_of_find?_eq_some found) (by rwa [name])

theorem ReadOnlyRoot.readable {P vars a} (root : ReadOnlyRoot P vars a) : ReadableRoot P vars a := by
  intro p x t v place name decl found
  obtain ⟨ty, ro, struct⟩ := root p x t v place name decl found
  exact ⟨ty, .inl ro, struct⟩

/-- Reading or copying a field of a borrowed struct parameter changes
nothing and types the read. -/
theorem fieldTyped {prog : Program} {P : List (Name × Ty)} {s : Check.State} {p : Place}
    (strict : Prop) (root : ReadableRoot P s.vars (.place p)) (h : fieldRead prog P p = true) (asRef : Bool) :
    CheckReads (usePlace prog asRef p) s (ScalarTypedAs prog strict s.vars (.place p)) := by
  obtain ⟨x, t, u, steps, inP, path, typed, scalar, notVar⟩ := fieldRead_parts h
  cases found : s.vars.find? (·.name == x) with
  | none =>
    have never : CheckReads (readPlace prog p) s (fun _ => False) := by
      rw [Check.readPlace_eq]
      exact CheckReads.bind (placeTyFound prog s path) fun _ ⟨v, hv⟩ => by rw [found] at hv; cases hv
    cases asRef with
    | true => rw [Check.usePlace_true]; exact never.weaken fun _ f => f.elim
    | false =>
      rw [Check.usePlace_false, Check.copyPlace_eq]
      exact CheckReads.bind never fun _ f => f.elim
  | some v =>
    obtain ⟨ty, access, S, hS⟩ := root p x t v rfl (placeRoot_of_fieldSteps path) inP found
    have notAlias : ∀ os m o i, v.access ≠ .alias os m o i :=
      ScalarAccess.notAlias (.inr access)
    have single : ∀ os, v.access ≠ .iteratorArray os := by
      intro os
      rcases access with h | h <;> rw [h] <;> exact Access.noConfusion
    rw [← ty] at typed
    have typedAs : ScalarTypedAs prog strict s.vars (.place p) u :=
      .field found (placeRoot_of_fieldSteps path) ⟨.inl access, S, hS⟩ notVar typed scalar
    cases asRef with
    | true =>
      rw [Check.usePlace_true]
      exact (readPlaceFields found notAlias single path typed).weaken fun _ hu => hu ▸ typedAs
    | false =>
      rw [Check.usePlace_false]
      exact (copyPlaceFields found notAlias single path typed scalar).weaken
        fun _ hu => hu ▸ typedAs

/-- Checking a field read of a struct parameter as an operand, in a frame
of the fragment, changes nothing and types the read. -/
theorem fieldUse {prog : Program} {P : List (Name × Ty)} {s : Check.State} {p : Place}
    (strict : Prop) (root : ReadableRoot P s.vars (.place p)) (h : fieldRead prog P p = true)
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.place p) late target arg) s
      (ScalarTypedAs prog strict s.vars (.place p)) := by
  obtain ⟨x, -, -, steps, -, path, -⟩ := fieldRead_parts h
  rw [Check.checkExprAs_place]
  exact CheckReads.bind (checkIndicesFields prog s path) fun _ _ => fieldTyped strict root h asRef

/-- Validation rejects a mutable borrow of a field whose root is
a read-only struct parameter. -/
theorem fieldNotMutable {prog : Program} {P : List (Name × Ty)} {s : Check.State} {p : Place}
    (root : ReadOnlyRoot P s.vars (.place p)) (h : fieldRead prog P p = true) (fit : Fit) :
    CheckReads (requireMutable p fit) s (fun _ => False) := by
  obtain ⟨x, t, -, steps, inP, path, -⟩ := fieldRead_parts h
  rw [Check.requireMutable_eq, (splitPlace_fields path).1]
  apply CheckReads.bind (lookupFound x s)
  intro v found
  obtain ⟨-, ro, -⟩ := root p x t v rfl (placeRoot_of_fieldSteps path) inP found
  simp only [ro, Check.canChange_readOnly, Bool.false_and, Bool.false_eq_true]
  exact CheckReads.fail _

end MojoGrimoire.Soundness
