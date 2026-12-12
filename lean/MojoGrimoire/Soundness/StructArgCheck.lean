import MojoGrimoire.Soundness.StructReadCheck
import MojoGrimoire.Soundness.StructGrammar
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Check.CallCases

/-!
The check of a field read `p.f` of a `read` struct parameter where an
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
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp only [placeRoot]
    exact placeRoot_of_fieldSteps (p := q) hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- The shape of a place of fields has its variable and no element of an
`Int`. -/
theorem shapeOf_fields (prog : Program) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → ∃ fs, shapeOf prog p = pure (x, fs) ∧ fs.contains .intElem = false
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    obtain ⟨rfl, -⟩ := path
    exact ⟨[], by rw [Check.shapeOf_var], rfl⟩
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    obtain ⟨fs, h, no⟩ := shapeOf_fields prog hq
    refine ⟨fs ++ [.field f], ?_, by rw [List.contains_append, no]; rfl⟩
    rw [Check.shapeOf_field, h, pure_bind]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- A place of fields goes through no element of an `Int`, so passing it
rejects nothing on that count. -/
theorem rejectIntElem_fields (prog : Program) {p : Place} {x : Name} {steps : List Step}
    (path : fieldSteps p = some (x, steps)) (check : CheckM Unit) :
    rejectIntElem prog p check = pure () := by
  obtain ⟨fs, h, none⟩ := shapeOf_fields prog path
  exact Check.rejectIntElem_of_not prog check (Check.intIndexed_of_shape prog h none)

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
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    rw [Check.placeTy_field]
    exact CheckReads.bind (placeTyFound prog s hq) fun _ h => (CheckReads.lift s _).weaken fun _ _ => h
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Reading or copying a field of a struct parameter, in a frame of the
fragment, changes nothing and types the read. -/
theorem fieldTyped {prog : Program} {L R : List Name} {P : List (Name × Ty)} {s : Check.State} {p : Place}
    (strict : Prop) (locals : LocalVars L R P s.vars) (h : fieldRead prog P p = true) (asRef : Bool) :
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
    have mem := List.mem_of_find?_eq_some found
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨ty, ro, S, hS⟩ := locals.struct mem (by rw [name]; exact inP)
    have notAlias : ∀ os m o i, v.access ≠ .alias os m o i := by intros; rw [ro]; simp
    rw [← ty] at typed
    have typedAs : ScalarTypedAs prog strict s.vars (.place p) u :=
      .field found (placeRoot_of_fieldSteps path) ⟨.inl ro, S, hS⟩ notVar typed scalar
    cases asRef with
    | true =>
      rw [Check.usePlace_true]
      exact (readPlaceFields found notAlias path (typeOfPath_of_pathTy typed)).weaken fun _ hu => hu ▸ typedAs
    | false =>
      rw [Check.usePlace_false]
      exact (copyPlaceFields found notAlias path (typeOfPath_of_pathTy typed) scalar).weaken
        fun _ hu => hu ▸ typedAs

/-- Checking a field read of a struct parameter as an operand, in a frame
of the fragment, changes nothing and types the read. -/
theorem fieldUse {prog : Program} {L R : List Name} {P : List (Name × Ty)} {s : Check.State} {p : Place}
    (strict : Prop) (locals : LocalVars L R P s.vars) (h : fieldRead prog P p = true)
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.place p) late target arg) s
      (ScalarTypedAs prog strict s.vars (.place p)) := by
  obtain ⟨x, -, -, steps, -, path, -⟩ := fieldRead_parts h
  rw [Check.checkExprAs_place]
  exact CheckReads.bind (checkIndicesFields prog s path) fun _ _ => fieldTyped strict locals h asRef

/-- A field of a `read` struct parameter cannot change: requiring that it
may rejects. -/
theorem fieldNotMutable {prog : Program} {L R : List Name} {P : List (Name × Ty)} {s : Check.State} {p : Place}
    (locals : LocalVars L R P s.vars) (h : fieldRead prog P p = true) (fit : Fit) :
    CheckReads (requireMutable p fit) s (fun _ => False) := by
  obtain ⟨x, t, -, steps, inP, path, -⟩ := fieldRead_parts h
  rw [Check.requireMutable_eq, (splitPlace_fields path).1]
  apply CheckReads.bind (lookupFound x s)
  intro v found
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨-, ro, -⟩ := locals.struct (List.mem_of_find?_eq_some found) (by rw [name]; exact inP)
  simp only [ro, Check.canChange_readOnly, Bool.false_and, Bool.false_eq_true]
  exact CheckReads.fail _

end MojoGrimoire.Soundness
