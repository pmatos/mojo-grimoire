import MojoGrimoire.Soundness.StructRead
import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarCheck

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
    cases mid with
    | struct s =>
      simp only [fieldOf] at hf
      cases found : findStruct prog s with
      | none => simp [found] at hf; cases hf
      | some sd =>
        cases declared : fieldTy sd f with
        | none => simp [found, declared] at hf; cases hf
        | some ft =>
          simp [found, declared] at hf
          cases hf
          exact .field found declared .nil
    | _ => simp [fieldOf] at hf; cases hf
  | .index .., _, _, path, _ | .transferred _, _, _, path, _ => by simp [fieldSteps] at path

/-- The variable a place of fields starts from is the one the checker
splits it at. -/
theorem splitPlace_fields {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → (splitPlace p).1 = x ∧ splitPlace.indexed p = false
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    exact ⟨path.1, rfl⟩
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    obtain ⟨split, flat⟩ := splitPlace_fields hq
    simp only [splitPlace, splitPlace.indexed, flat, Bool.false_eq_true, ite_false]
    exact ⟨split, trivial⟩
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- A place of fields has no indices to check. -/
theorem indicesOf_fields (prog : Program) {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → indicesOf prog p = pure ()
  | .var _, _, _ => by rw [indicesOf]
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    rw [indicesOf]
    exact indicesOf_fields prog hq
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
    rw [Check.placeTy, ScalarCheck.bindOk _ (placeTy_fields found q inner mid hq hmid)]
    cases h : fieldOf prog mid f with
    | error e => simp [Except.toOption, h] at hf
    | ok w =>
      simp only [Except.toOption, h, Option.some.injEq] at hf
      subst hf
      rfl
  | .index .., _, _, path, _ | .transferred _, _, _, path, _ => by simp [fieldSteps] at path

/-- A check that either rejects or changes nothing reads the state. -/
theorem requireInitReads (v : VarState) (p : Place) (s : Check.State) :
    CheckReads (requireInit v p) s (fun _ => True) := by
  unfold requireInit
  dsimp only
  split
  · exact CheckReads.pure _ trivial
  · unfold flowThrow flowThrowAt flowCheckAt
    apply CheckReads.bind (CheckReads.get s)
    intro state _
    split <;> first | exact CheckReads.fail _ | exact CheckReads.pure _ trivial

/-- A check that succeeds from every state with the frame of `s` and any
changes recorded, keeping that state, reads `s`. -/
theorem CheckReads.ofRun {α : Type} {x : CheckM α} {s : Check.State} {a : α} {post : α → Prop}
    (run : ∀ c, x.run {s with changes := c} = .ok (a, {s with changes := c})) (h : post a) :
    CheckReads x s post := by
  intro c b s' ok
  rw [run c] at ok
  cases ok
  exact ⟨rfl, h⟩

/-- Checking a read of a field of a variable that is no reference bound
with `ref`, by value or by reference, changes nothing, and success gives
the type the path of fields leads to. -/
theorem fieldReadReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {p : Place}
    {steps : List Step} {t : Ty} (found : s.vars.find? (·.name == x) = some v)
    (notAlias : ∀ os m o i, v.access ≠ .alias os m o i) (path : fieldSteps p = some (x, steps))
    (typed : typeOfPath prog v.ty p = some t) (scalar : t = .int ∨ t = .bool)
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.place p) late target arg) s (fun u => u = t) := by
  have found' : ∀ c, ({s with changes := c} : Check.State).vars.find? (·.name == x) = some v :=
    fun _ => found
  have read : CheckReads (readPlace prog p) s (fun u => u = t) := by
    unfold readPlace
    apply CheckReads.bind (CheckReads.ofRun (fun c => placeTy_fields (found' c) p steps t path typed) rfl)
    rintro _ rfl
    rw [(splitPlace_fields path).1]
    apply CheckReads.bind (CheckReads.ofRun (fun c => ScalarCheck.lookup_found (found' c)) rfl)
    rintro _ rfl
    split
    · rename_i os m o i h
      exact absurd h (notAlias os m o i)
    · exact CheckReads.bind (requireInitReads v p s) fun _ _ => CheckReads.pure _ rfl
  simp only [checkExprAs, checkIndices, indicesOf_fields prog path, usePlace]
  apply CheckReads.bind (CheckReads.typedFirst _ (CheckReads.pure (post := fun _ => True) s trivial))
  intro _ _
  cases asRef with
  | true => exact read
  | false =>
    unfold copyPlace
    apply CheckReads.bind read
    rintro _ rfl
    apply CheckReads.bind (CheckReads.ofRun (post := fun _ => True) (fun c => ScalarCheck.implicitScalar scalar) trivial)
    intro _ _
    exact CheckReads.pure _ rfl

end MojoGrimoire.Soundness
