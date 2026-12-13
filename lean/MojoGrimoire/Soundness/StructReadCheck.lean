import MojoGrimoire.Soundness.StructRead
import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Check.PlaceCases

/-!
The check of a read of a field of a struct variable, `x.f.g`. The checker
types the place from its variable outward, each field by its struct's
declaration, and requires the part read to be initialized where it
validates ownership; it changes nothing. The type it gives is the one the
path of fields leads to (`FieldPath`), so the run reads a value of it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The type that the place of fields `p` has when its variable has the
type `t`: each field is looked up in the struct of the type before it. -/
def typeOfPath (prog : Program) (t : Ty) : Place → Option Ty
  | .var _ => some t
  | .field q f => (typeOfPath prog t q).bind fun u => (fieldOf prog u f).toOption
  | _ => none

/-- A path of fields followed by one more field. -/
theorem FieldPath.snoc {prog : Program} {t mid u : Ty} {steps : List Step} {f : Name}
    (h : FieldPath prog t steps mid) (last : FieldPath prog mid [.field f] u) :
    FieldPath prog t (steps ++ [.field f]) u := by
  induction h with
  | nil => exact last
  | field found declared _ ih => exact .field found declared (ih last)

/-- The type of the place of fields `p` is the type that its path of
fields leads to. -/
theorem fieldPath_of_typeOf {prog : Program} {t : Ty} {x : Name} :
    ∀ (p : Place) (steps : List Step) (u : Ty), fieldSteps p = some (x, steps) →
      typeOfPath prog t p = some u → FieldPath prog t steps u
  | .var _, steps, u, path, typed => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    simp only [typeOfPath, Option.some.injEq] at typed
    obtain ⟨-, rfl⟩ := path
    subst typed
    exact .nil
  | .field q f, steps, u, path, typed => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp only [typeOfPath, Option.bind_eq_some_iff] at typed
    obtain ⟨mid, hmid, hf⟩ := typed
    refine (fieldPath_of_typeOf q inner mid hq hmid).snoc ?_
    have ok : fieldOf prog mid f = .ok u := by
      cases h : fieldOf prog mid f with
      | error e => simp [h, Except.toOption] at hf
      | ok w => simp only [h, Except.toOption, Option.some.injEq] at hf; rw [hf]
    obtain ⟨s, sd, rfl, found, declared⟩ := Check.fieldOf_ok ok
    exact .field found declared .nil
  | .index .., _, _, path, _ | .transferred _, _, _, path, _ => by simp [fieldSteps] at path

/-- The variable a place of fields starts from is the one the checker
splits it at. -/
theorem splitPlace_fields {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → (splitPlace p).1 = x ∧ splitPlace.indexed p = false
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    rw [Check.splitPlace_var, Check.indexed_var]
    exact ⟨path.1, rfl⟩
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    obtain ⟨split, flat⟩ := splitPlace_fields hq
    rw [Check.splitPlace_field, Check.indexed_field, flat]
    exact ⟨split, rfl⟩
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- A place of fields has no indices to check. -/
theorem indicesOf_fields (prog : Program) (typed : Bool) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → indicesOf prog typed p = pure ()
  | .var _, _, _ => by rw [Check.indicesOf_atVar]
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    rw [Check.indicesOf_atField]
    exact indicesOf_fields prog typed hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- A place of fields goes through no getter. -/
theorem throughGetter_fields (prog : Program) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → throughGetter prog p = pure false
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    rw [throughGetter]
    exact throughGetter_fields prog hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- The checker types a place of fields of a variable it finds by its
path of fields, and changes nothing. -/
theorem placeTy_fields {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) :
    ∀ (p : Place) (steps : List Step) (u : Ty), fieldSteps p = some (x, steps) →
      typeOfPath prog v.ty p = some u → (Check.placeTy prog p).run s = .ok (u, s)
  | .var _, steps, u, path, typed => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    obtain ⟨rfl, -⟩ := path
    simp only [typeOfPath, Option.some.injEq] at typed
    subst typed
    exact ScalarCheck.typeOf_var found
  | .field q f, steps, u, path, typed => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp only [typeOfPath, Option.bind_eq_some_iff] at typed
    obtain ⟨mid, hmid, hf⟩ := typed
    rw [Check.placeTy_field, ScalarCheck.bindOk _
      (Check.rejectLackedMember_typed prog q f s s mid (placeTy_fields found q inner mid hq hmid)),
      ScalarCheck.bindOk _ (placeTy_fields found q inner mid hq hmid)]
    cases h : fieldOf prog mid f with
    | error e => simp [Except.toOption, h] at hf
    | ok w =>
      simp only [Except.toOption, h, Option.some.injEq] at hf
      subst hf
      rfl
  | .index .., _, _, path, _ | .transferred _, _, _, path, _ => by simp [fieldSteps] at path

/-- A check of the flow phase either rejects or changes nothing. -/
theorem flowThrowReads (err : CheckError) (s : Check.State) :
    CheckReads (flowThrow err) s (fun _ => True) := by
  intro c a s' ok
  rw [Check.flowThrow_run] at ok
  split at ok <;> cases ok
  exact ⟨rfl, trivial⟩

/-- Requiring a place initialized either rejects or changes nothing. -/
theorem requireInitReads (v : VarState) (p : Place) (s : Check.State) :
    CheckReads (requireInit v p) s (fun _ => True) := by
  rw [Check.requireInit_eq]
  split
  · exact CheckReads.pure _ trivial
  · exact flowThrowReads _ s

/-- A check that succeeds from every state with the frame of `s` and any
changes recorded, keeping that state, reads `s`. -/
theorem CheckReads.ofRun {α : Type} {x : CheckM α} {s : Check.State} {a : α} {post : α → Prop}
    (run : ∀ c, x.run {s with changes := c} = .ok (a, {s with changes := c})) (h : post a) :
    CheckReads x s post := by
  intro c b s' ok
  rw [run c] at ok
  cases ok
  exact ⟨rfl, h⟩

/-- Reading a place of fields of a variable that is no reference bound
with `ref` changes nothing, and success gives the type the path of fields
leads to. -/
theorem readPlaceFields {prog : Program} {s : Check.State} {x : Name} {v : VarState} {p : Place}
    {steps : List Step} {t : Ty} (found : s.vars.find? (·.name == x) = some v)
    (notAlias : ∀ os m o i, v.access ≠ .alias os m o i) (path : fieldSteps p = some (x, steps))
    (typed : typeOfPath prog v.ty p = some t) :
    CheckReads (readPlace prog p) s (fun u => u = t) := by
  have found' : ∀ c, ({s with changes := c} : Check.State).vars.find? (·.name == x) = some v :=
    fun _ => found
  rw [Check.readPlace_eq]
  apply CheckReads.bind (CheckReads.ofRun (fun c => placeTy_fields (found' c) p steps t path typed) rfl)
  rintro _ rfl
  rw [(splitPlace_fields path).1]
  apply CheckReads.bind (CheckReads.ofRun (fun c => ScalarCheck.lookup_found (found' c)) rfl)
  rintro _ rfl
  split
  · rename_i os m o i h
    exact absurd h (notAlias os m o i)
  · exact CheckReads.bind (requireInitReads v p s) fun _ _ => CheckReads.pure _ rfl

/-- Copying a scalar read from a place of fields of a variable that is no
reference bound with `ref` changes nothing, and success gives the type
the path of fields leads to. -/
theorem copyPlaceFields {prog : Program} {s : Check.State} {x : Name} {v : VarState} {p : Place}
    {steps : List Step} {t : Ty} (found : s.vars.find? (·.name == x) = some v)
    (notAlias : ∀ os m o i, v.access ≠ .alias os m o i) (path : fieldSteps p = some (x, steps))
    (typed : typeOfPath prog v.ty p = some t) (scalar : t = .int ∨ t = .bool) :
    CheckReads (copyPlace prog p) s (fun u => u = t) := by
  rw [Check.copyPlace_eq]
  apply CheckReads.bind (readPlaceFields found notAlias path typed)
  rintro _ rfl
  apply CheckReads.bind (CheckReads.ofRun (post := fun _ => True) (fun c => ScalarCheck.implicitScalar scalar) trivial)
  intro _ _
  exact CheckReads.pure _ rfl

/-- Checking the indices of a place of fields changes nothing. -/
theorem checkIndicesFields (prog : Program) (s : Check.State) {p : Place} {x : Name} {steps : List Step}
    (path : fieldSteps p = some (x, steps)) : CheckReads (checkIndices prog p) s (fun _ => True) := by
  rw [Check.checkIndices_eq, throughGetter_fields prog path]
  simp only [pure_bind, indicesOf_fields prog _ path]
  exact CheckReads.pure s trivial

/-- Looking up a variable only reads the state. -/
theorem lookupReads (x : Name) (s : Check.State) : CheckReads (Check.lookup x) s (fun _ => True) := by
  intro c a s' ok
  rw [Check.lookup_run] at ok
  split at ok <;> cases ok
  exact ⟨rfl, trivial⟩

/-- Finding a variable only reads the state. -/
theorem findVarReads (x : Name) (s : Check.State) : CheckReads (findVar x) s (fun _ => True) := by
  intro c a s' ok
  rw [Check.findVar_run] at ok
  cases ok
  exact ⟨rfl, trivial⟩

/-- The check of a lacked member only reads the state. -/
theorem lackedReads (prog : Program) (p : Place) (m : Name) (s : Check.State) :
    CheckReads (rejectLackedMember prog p m) s (fun _ => True) := by
  intro c a s' ok
  rw [Check.rejectLackedMember_readOnly prog p m _ s' a ok]
  exact ⟨rfl, trivial⟩

/-- Typing any place only reads the state. -/
theorem placeTyReads (prog : Program) (s : Check.State) :
    ∀ p : Place, CheckReads (Check.placeTy prog p) s (fun _ => True)
  | .var x => by
    rw [Check.placeTy_var]
    exact CheckReads.bind (lookupReads x s) fun _ _ => CheckReads.pure _ trivial
  | .field q f => by
    rw [Check.placeTy_field]
    apply CheckReads.bind (lackedReads prog q f s)
    intro _ _
    apply CheckReads.bind (placeTyReads prog s q)
    intro t _
    exact (CheckReads.lift s _).weaken fun _ _ => trivial
  | .index q i => by
    rw [Check.placeTy_index]
    apply CheckReads.bind (placeTyReads prog s q)
    intro t _
    exact (CheckReads.lift s _).weaken fun _ _ => trivial
  | .transferred q => by
    rw [Check.placeTy_transferred]
    exact placeTyReads prog s q

/-- Finding the shape of any place only reads the state. -/
theorem shapeOfReads (prog : Program) (s : Check.State) :
    ∀ p : Place, CheckReads (Check.shapeOf prog p) s (fun _ => True)
  | .var x => by rw [Check.shapeOf_var]; exact CheckReads.pure _ trivial
  | .field q f => by
    rw [Check.shapeOf_field]
    exact CheckReads.bind (shapeOfReads prog s q) fun _ _ => CheckReads.pure _ trivial
  | .index q i => by
    rw [Check.shapeOf_index]
    apply CheckReads.bind (shapeOfReads prog s q)
    intro _ _
    exact CheckReads.bind (placeTyReads prog s q) fun _ _ => CheckReads.pure _ trivial
  | .transferred q => by
    rw [Check.shapeOf_transferred]
    exact shapeOfReads prog s q

/-- Each check of a list that only reads the state, run in turn, only
reads it. -/
theorem CheckReads.mapM {α β : Type} {s : Check.State} (f : α → CheckM β)
    (each : ∀ a, CheckReads (f a) s (fun _ => True)) :
    ∀ xs : List α, CheckReads (xs.mapM f) s (fun _ => True)
  | [] => CheckReads.pure _ trivial
  | x :: rest => by
    rw [List.mapM_cons]
    exact CheckReads.bind (each x) fun _ _ =>
      CheckReads.bind (CheckReads.mapM f each rest) fun _ _ => CheckReads.pure _ trivial

/-- Whether a place may be changed through only reads the frame. -/
theorem subscriptsReads (p : Place) (s : Check.State) :
    CheckReads (subscriptsMutable p) s (fun _ => True) := by
  rw [Check.subscriptsMutable_eq]
  split
  · exact CheckReads.pure _ trivial
  · rw [Check.mayChange_eq]
    exact CheckReads.bind (findVarReads _ s) fun _ _ => CheckReads.pure _ trivial

/-- Finding where a place passed to a call is only reads the state. -/
theorem passedPlaceReads (prog : Program) (s : Check.State) (c : Conv) (p : Place) :
    CheckReads (passedPlace prog c p) s (fun _ => True) := by
  rw [Check.passedPlace_eq]
  apply CheckReads.bindGet
  intro _
  apply CheckReads.bind (CheckReads.mapM (placeShape prog) (fun q => by
    rw [Check.placeShape_eq]
    exact CheckReads.catchAll (CheckReads.bind (shapeOfReads prog s q) fun _ _ => CheckReads.pure _ trivial)
      fun _ => CheckReads.pure _ trivial) _)
  intro _ _
  exact CheckReads.bind (subscriptsReads p s) fun _ _ => CheckReads.pure _ trivial

/-- Requiring that no change since the `k`th invalidated a place only
reads the state. -/
theorem requireUnchangedReads (prog : Program) (p : Place) (k : Nat) (s : Check.State) :
    CheckReads (requireUnchanged prog p k) s (fun _ => True) := by
  rw [Check.requireUnchanged_eq]
  apply CheckReads.bindGet
  intro _
  dsimp only
  split
  · exact CheckReads.pure _ trivial
  · refine CheckReads.bind (CheckReads.forIn_unit _ _ fun q _ => ?_) fun _ _ => CheckReads.pure _ trivial
    apply CheckReads.bind (shapeOfReads prog s q)
    intro _ _
    split
    · exact CheckReads.bind (flowThrowReads _ s) fun _ _ => CheckReads.pure _ trivial
    · exact CheckReads.pure _ trivial

/-- Reading any place only reads the state. -/
theorem readPlaceReads (prog : Program) (p : Place) (s : Check.State) :
    CheckReads (readPlace prog p) s (fun _ => True) := by
  rw [Check.readPlace_eq]
  apply CheckReads.bind (placeTyReads prog s p)
  intro _ _
  apply CheckReads.bind (lookupReads _ s)
  intro v _
  split
  · apply CheckReads.bindGet
    intro _
    dsimp only
    split
    all_goals
      try (apply CheckReads.bind (flowThrowReads _ s); intro _ _)
      refine CheckReads.bind (CheckReads.forIn_unit _ _ fun o _ => ?_) fun _ _ => CheckReads.pure _ trivial
      exact CheckReads.bind (lookupReads _ s) fun _ _ =>
        CheckReads.bind (requireInitReads _ o s) fun _ _ => CheckReads.pure _ trivial
  · exact CheckReads.bind (requireInitReads v p s) fun _ _ => CheckReads.pure _ trivial

end MojoGrimoire.Soundness
