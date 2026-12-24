import MojoGrimoireProofs.Soundness.StructRead
import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Check.PlaceCases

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
  | .field q f => match typeOfPath prog t q with
    | some (.struct s) => (prog.structs.find? (·.name == s)).bind (declaredTy · f)
    | _ => none
  | _ => none

/-- A field has a type only as a declared field of a struct. -/
theorem typeOfPath_field {prog : Program} {t u : Ty} {q : Place} {f : Name}
    (h : typeOfPath prog t (.field q f) = some u) :
    ∃ s sd, typeOfPath prog t q = some (.struct s) ∧ Declares prog s sd ∧ declaredTy sd f = some u := by
  simp only [typeOfPath] at h
  split at h
  · next s typed =>
    obtain ⟨sd, found, declared⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨s, sd, typed, found, declared⟩
  · cases h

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
    obtain ⟨s, sd, before, found, declared⟩ := typeOfPath_field typed
    exact (fieldPath_of_typeOf q inner _ hq before).snoc (.field found declared .nil)
  | .index .., _, _, path, _ | .transferred _, _, _, path, _ | .deref .., _, _, path, _ => by simp [fieldSteps] at path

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

/-- A check that succeeds from every state with the frame of `s` and any
changes recorded, keeping that state, reads `s`. -/
theorem CheckReads.ofRun {α : Type} {x : CheckM α} {s : Check.State} {a : α} {post : α → Prop}
    (run : ∀ c, x.run {s with changes := c} = .ok (a, {s with changes := c})) (h : post a) :
    CheckReads x s post := by
  intro c b s' ok
  rw [run c] at ok
  cases ok
  exact ⟨rfl, h⟩

/-- Finding a variable only reads the state. -/
theorem findVarReads (x : Name) (s : Check.State) : CheckReads (findVar x) s (fun _ => True) := by
  intro c a s' ok
  rw [Check.findVar_run] at ok
  cases ok
  exact ⟨rfl, trivial⟩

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

end MojoGrimoire.Soundness
