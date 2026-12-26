import MojoGrimoireProofs.Soundness.StructRead
import MojoGrimoireProofs.Soundness.StructPlaces
import MojoGrimoireProofs.Check.LocationReads
import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Check.PlaceCases
import MojoGrimoireProofs.Check.StateReads
import MojoGrimoireProofs.Check.InitializerPaths

/-!
The check of a read of a field of a struct variable, `x.f.g`. The checker
types the place from its variable outward, each field by its struct's
declaration, and requires the part read to be initialized where it
validates ownership; it changes nothing. The type it gives is the one the
path of fields leads to (`FieldPath`), so the run reads a value of it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A field has a type only as a declared field of a struct. -/
theorem pathTy_field {prog : Program} {t u : Ty} {q : Place} {f : Name}
    (h : pathTy prog t (.field q f) = some u) :
    ∃ s sd, pathTy prog t q = some (.struct s) ∧ Declares prog s sd ∧ declaredTy sd f = some u ∧
      ownMembers s = false ∧ isElementField f = false := by
  simp only [pathTy] at h
  split at h
  · next s typed =>
    split at h
    · cases h
    · next plain =>
      obtain ⟨sd, found, declared⟩ := Option.bind_eq_some_iff.mp h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at plain
      exact ⟨s, sd, typed, ⟨found, ends_of_own plain.1⟩, declared, plain⟩
  · cases h

/-- A declared field of a struct is a member of its declared type, if it has
one: no method of the struct has its name. The field can then be read. -/
theorem memberTy_declared {prog : Program} {s f : Name} {sd : StructDecl} {u : Ty} (found : Declares prog s sd)
    (declared : declaredTy sd f = some u) {r : Ty} (ok : memberTy prog f (.struct s) = .ok r) :
    r = u ∧ fieldOf prog (.struct s) f = .ok u := by
  unfold memberTy at ok
  split at ok
  · cases ok
  · split at ok <;> split at ok <;> first
      | contradiction
      | (cases field : fieldOf prog (.struct s) f with
        | error => rw [field] at ok; cases ok
        | ok t =>
          rw [field] at ok
          cases ok
          obtain rfl := fieldOf_found found.found (fieldTy_declared declared) (declaredTy_some.mp declared).2 field
          exact ⟨rfl, rfl⟩)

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
      pathTy prog t p = some u → FieldPath prog t steps u
  | .var _, steps, u, path, typed => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    simp only [pathTy, Option.some.injEq] at typed
    obtain ⟨-, rfl⟩ := path
    subst typed
    exact .nil
  | .field q f, steps, u, path, typed => by
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨s, sd, before, found, declared, -⟩ := pathTy_field typed
    exact (fieldPath_of_typeOf q inner _ hq before).snoc (.field found declared .nil)
  | .index .., _, _, path, _ | .transferred _, _, _, path, _ | .deref .., _, _, path, _ => by simp [fieldSteps] at path

/-- The variable a place of fields starts from is the one the checker
splits it at. -/
theorem splitPlace_fields {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → (splitPlace p).1 = x ∧ splitPlace.indexed p = false
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    rw [Check.splitPlace_var, Check.indexed_var]
    exact ⟨path.1, rfl⟩
  | .field q f, _, path => by
    have named := fieldSteps_named path
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    obtain ⟨split, flat⟩ := splitPlace_fields hq
    rw [Check.splitPlace_field, Check.indexed_field _ _ named, flat]
    exact ⟨split, rfl⟩
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- A place of fields has no indices to check. -/
theorem indicesOf_fields (prog : Program) (typed : Bool) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → indicesOf prog typed p = pure ()
  | .var _, _, _ => by rw [Check.indicesOf_atVar]
  | .field q f, _, path => by
    have named := fieldSteps_named path
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    rw [Check.indicesOf_atField _ _ _ _ named]
    exact indicesOf_fields prog typed hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- A place of fields goes through no getter. -/
theorem throughGetter_fields (prog : Program) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → throughGetter prog p = pure false
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    have named := fieldSteps_named path
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    rw [throughGetter]
    exact throughGetter_fields prog hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- The checker types a place of fields of a variable it finds by its
path of fields, if at all, and changes nothing. Each of the fields can then be read. -/
theorem placeTy_fields {prog : Program} {s out : Check.State} {r : Ty} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) :
    ∀ (p : Place) (steps : List Step) (u : Ty), fieldSteps p = some (x, steps) →
      pathTy prog v.ty p = some u → (Check.placeTy prog p).run s = .ok (r, out) → r = u ∧ out = s ∧
        DeclaredPath prog v.ty (splitPlace p).2 ∧ partTy prog v.ty (splitPlace p).2 = u
  | .var _, steps, u, path, typed, ok => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    obtain ⟨rfl, -⟩ := path
    simp only [pathTy, Option.some.injEq] at typed
    subst typed
    rw [ScalarCheck.typeOf_var found] at ok
    cases ok
    rw [Check.splitPlace_var]
    exact ⟨rfl, rfl, trivial, rfl⟩
  | .field q f, steps, u, path, typed, ok => by
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    obtain ⟨k, sd, before, declares, declared, -, -⟩ := pathTy_field typed
    have member : (rejectLackedMember prog q f).run s = .ok ((), s) := by
      cases q with
      | var z =>
        simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at hq
        exact Check.rejectLackedMember_found prog f (hq.1 ▸ found)
      | field q g =>
        rw [rejectLackedMember_run]
        cases q with
        | var z =>
          obtain ⟨⟨z', _⟩, at', eq⟩ := fieldSteps_field hq
          simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at at' eq
          obtain rfl : z = y := at'.1.trans eq.1
          dsimp only [lackedOf?]
          cases lackedPart? prog z g f with
          | none => rfl
          | some err => simp only [found, Option.isNone_some, Bool.false_eq_true, ite_false]
        | _ => rfl
      | deref => simp [fieldSteps] at hq
      | _ => rfl
    rw [Check.placeTy_field, ScalarCheck.bindOk _ member] at ok
    obtain ⟨t, mid, inside, last⟩ := CallInput.bind_success ok
    obtain ⟨rfl, rfl, declaredTo, ends⟩ := placeTy_fields found q inner _ hq before inside
    cases typed : memberTy prog f (.struct k) with
    | error => rw [typed] at last; cases last
    | ok t =>
      rw [typed] at last
      cases last
      obtain ⟨same, field⟩ := memberTy_declared declares declared typed
      simp only [Check.splitPlace_field, (splitPlace_fields hq).2, Bool.false_eq_true, ite_false]
      exact ⟨same, trivial, declaredTo.snoc _ (ends ▸ fieldName_of_typedField declares declared) (ends ▸ field)⟩
  | .index .., _, _, path, _, _ | .transferred _, _, _, path, _, _ => by simp [fieldSteps] at path

/-- Typing a place of fields changes nothing, and success gives the type that
its path of fields leads to. -/
theorem placeTyFields {prog : Program} {s : Check.State} {x : Name} {v : VarState} {p : Place} {steps : List Step} {u : Ty}
    (found : s.vars.find? (·.name == x) = some v) (path : fieldSteps p = some (x, steps)) (typed : pathTy prog v.ty p = some u) :
    CheckReads (Check.placeTy prog p) s (· = u) := by
  intro c a s' ok
  obtain ⟨rfl, rfl, -⟩ := placeTy_fields (s := {s with changes := c}) found p steps u path typed ok
  exact ⟨rfl, rfl⟩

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

/-- What a read asks of a case of an `enum` only reads the state. -/
theorem roomReads (prog : Program) (s : Check.State) (p : Place) : CheckReads (Check.requireRoom prog p) s (fun _ => True) :=
  CheckReads.ofReadOnly (TypeCleanup.room_readonly prog p) s

/-- Reading a place of fields of a variable that is no reference bound
with `ref` changes nothing, and success gives the type the path of fields
leads to. -/
theorem readPlaceFields {prog : Program} {s : Check.State} {x : Name} {v : VarState} {p : Place}
    {steps : List Step} {t : Ty} (found : s.vars.find? (·.name == x) = some v)
    (notAlias : ∀ os m o i, v.access ≠ .alias os m o i) (single : ∀ os, v.access ≠ .iteratorArray os) (path : fieldSteps p = some (x, steps))
    (typed : pathTy prog v.ty p = some t) :
    CheckReads (readPlace prog p) s (fun u => u = t) := by
  rw [Check.readPlace_eq]
  apply CheckReads.bind (placeTyFields found path typed)
  rintro _ rfl
  refine CheckReads.bind (P := fun _ => True) (fun c a s' ok => ?_) fun _ _ =>
    CheckReads.bind (roomReads prog s p) fun _ _ => CheckReads.pure _ rfl
  exact requireInitReads v p s c a s' (Check.requireReadable_init (s := {s with changes := c})
    (by rw [(splitPlace_fields path).1]; exact found) notAlias single ok)

/-- Copying a scalar read from a place of fields of a variable that is no
reference bound with `ref` changes nothing, and success gives the type
the path of fields leads to. -/
theorem copyPlaceFields {prog : Program} {s : Check.State} {x : Name} {v : VarState} {p : Place}
    {steps : List Step} {t : Ty} (found : s.vars.find? (·.name == x) = some v)
    (notAlias : ∀ os m o i, v.access ≠ .alias os m o i) (single : ∀ os, v.access ≠ .iteratorArray os) (path : fieldSteps p = some (x, steps))
    (typed : pathTy prog v.ty p = some t) (scalar : t = .int ∨ t = .bool) :
    CheckReads (copyPlace prog p) s (fun u => u = t) := by
  rw [Check.copyPlace_eq]
  apply CheckReads.bind (readPlaceFields found notAlias single path typed)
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

/-- Typing any place only reads the state. -/
theorem placeTyReads (prog : Program) (s : Check.State) (p : Place) :
    CheckReads (Check.placeTy prog p) s (fun _ => True) :=
  CheckReads.ofReadOnly (CallInput.type_readonly prog p) s

/-- Finding the shape of any place only reads the state. -/
theorem shapeOfReads (prog : Program) (s : Check.State) (p : Place) :
    CheckReads (Check.shapeOf prog p) s (fun _ => True) :=
  CheckReads.ofReadOnly (CallInput.shape_readonly prog p) s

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

/-- Requiring that no change since the `k`th invalidated a place only
reads the state. -/
theorem requireUnchangedReads (prog : Program) (p : Place) (k : Nat) (s : Check.State) :
    CheckReads (requireUnchanged prog p k) s (fun _ => True) :=
  CheckReads.ofReadOnly (Check.requireUnchanged_readonly prog p k) s

/-- Reading any place only reads the state. -/
theorem readPlaceReads (prog : Program) (p : Place) (s : Check.State) :
    CheckReads (readPlace prog p) s (fun _ => True) :=
  CheckReads.ofReadOnly (TypeCleanup.read_readonly prog p) s

end MojoGrimoire.Soundness
