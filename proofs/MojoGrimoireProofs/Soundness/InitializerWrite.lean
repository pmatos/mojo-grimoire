import MojoGrimoireProofs.Soundness.InitializerStore

/-!
A write to a path of the receiver. Evaluation locates the path without
indices, reads the old part, stores the narrowed value and destroys the
old part if it held a value. Even a repeated scalar write is safe.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A field path of `self`, with the same steps in validation and at run
time. The path has at least one field. -/
structure ReceiverField (prog : Program) (name : Name) (p : Place) (t : Ty) : Prop where
  steps : fieldSteps p = some ("self", (splitPlace p).2.map Step.field)
  field : ∀ x, p ≠ .var x
  typed : typeOfPath prog (.struct name) p = some t

variable {prog : Program} {name : Name} {p : Place} {t : Ty} {m : Machine} {loc : Nat}
  {val : Value} {pending : List Path}

theorem ReceiverField.declared (path : ReceiverField prog name p t) :
    FieldPath prog (.struct name) ((splitPlace p).2.map Step.field) t :=
  fieldPath_of_typeOf p _ t path.steps path.typed

/-- A place made of fields alone needs no index evaluation. -/
theorem fixIndices_fields (index : Expr → EvalM Int) (locate : Place → EvalM Ref) {root : Name} :
    ∀ {q : Place} {steps : List Step}, fieldSteps q = some (root, steps) →
      fixIndices index locate q = pure q
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨_, _⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, _⟩ := eq
    rw [fixIndices, fixIndices_fields index locate hq, pure_bind]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Descending through an empty receiver by fields finds only empty parts. -/
theorem emptyFieldPath {old : Value} {path : Path} (empty : val.empty = true)
    (part : val.part (path.map Step.field) = some old) : old.empty = true := by
  induction path generalizing val with
  | nil => cases part; exact empty
  | cons f rest ih =>
    cases val with
    | uninit => exact Value.part_uninit part ▸ rfl
    | struct s fs =>
      simp only [Value.empty, Bool.and_eq_true] at empty
      obtain ⟨w, found, read⟩ := Option.bind_eq_some_iff.mp part
      apply ih _ read
      have all := empty.2
      clear empty part
      induction fs with
      | nil => cases found
      | cons head fs ih =>
        obtain ⟨g, u⟩ := head
        simp only [Value.emptyFields, Bool.and_eq_true] at all
        simp only [List.lookup] at found
        split at found
        · cases found; exact all.1
        · exact ih found all.2
    | _ => cases empty

/-- An empty slot needs no destruction. At a scalar type, a slot that is
no longer empty always holds a complete value. -/
theorem oldField {old : Value} {path : Path}
    (typed : InitializerValue prog t old) (part : val.part (path.map Step.field) = some old)
    (prior : val.empty = true ∨ t = .int ∨ t = .bool) :
    old.empty = true ∨ ScalarValue t old := by
  rcases prior with empty | scalar
  · exact .inl (emptyFieldPath empty part)
  · cases typed with
    | uninit => exact .inl rfl
    | scalar h => exact .inr h
    | _ => rcases scalar with h | h <;> cases h

end MojoGrimoire.Soundness
