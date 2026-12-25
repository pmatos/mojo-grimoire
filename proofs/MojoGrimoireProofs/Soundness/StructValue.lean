import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoireProofs.Soundness.ScalarOperators
import MojoGrimoireProofs.Soundness.ValuePart
import MojoGrimoireProofs.Check.EnvCases

/-!
The whole values of the struct fragment: an `Int`, a `Bool`, or a struct
of the program with each of its declared fields, in order, holding a whole
value of the field's type. A whole value can be read and holds something. A path of fields of a struct type leads to
a whole value of the type it reaches.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- No struct of the program has a `__deinit__`. -/
def NoDeinit (prog : Program) : Prop := ∀ sd ∈ prog.structs, sd.deinit = none

/-- A program none of whose structs declares a destructor has no
`__deinit__`. -/
theorem noDeinit_of {prog : Program} {P : StructDecl → Prop}
    (h : ∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ P sd) : NoDeinit prog := by
  intro sd mem
  exact Check.deinit_of_declaresDestructor (h sd mem).1

mutual
/-- A whole value of the type `t`: a scalar of a scalar type, or a struct
of the program with its declared fields, each whole. -/
inductive WholeValue (prog : Program) : Ty → Value → Prop where
  | scalar {t v} (typed : ScalarValue t v) : WholeValue prog t v
  | struct {s sd fs} (found : Check.Declares prog s sd) (fields : WholeFields prog sd.fields fs) :
      WholeValue prog (.struct s) (.struct s fs)

/-- The fields `fs` of a value follow the declared fields `ds`: the same
names in the same order, each holding a whole value of its declared type. -/
inductive WholeFields (prog : Program) : List (Name × Ty) → List (Name × Value) → Prop where
  | nil : WholeFields prog [] []
  | cons {x t v ds fs} (head : WholeValue prog t v) (tail : WholeFields prog ds fs) :
      WholeFields prog ((x, t) :: ds) ((x, v) :: fs)
end

mutual
/-- A whole value stays one of its type when its integer literals narrow. -/
theorem WholeValue.narrow {prog : Program} {t : Ty} {v : Value} (h : WholeValue prog t v) :
    WholeValue prog t v.narrow := by
  cases h with
  | scalar typed => exact .scalar typed.narrow
  | struct found fields => exact .struct found fields.narrow

/-- Whole fields stay whole when their values narrow. -/
theorem WholeFields.narrow {prog : Program} {ds : List (Name × Ty)} {fs : List (Name × Value)}
    (h : WholeFields prog ds fs) : WholeFields prog ds (Value.narrowFields fs) := by
  cases h with
  | nil => exact .nil
  | cons head tail => exact .cons head.narrow tail.narrow
end

mutual
/-- A whole value holds something. -/
theorem WholeValue.notEmpty {prog : Program} : {t : Ty} → {v : Value} → WholeValue prog t v →
    v.empty = false
  | _, _, .scalar typed => by cases typed <;> rfl
  | _, _, .struct (fs := []) _ _ => rfl
  | _, _, .struct (fs := _ :: _) _ fields => by
    simp only [Value.empty, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    exact WholeFields.notEmpty fields (by simp)

/-- Fields that are not none hold something. -/
theorem WholeFields.notEmpty {prog : Program} : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    WholeFields prog ds fs → fs ≠ [] → Value.emptyFields fs = false
  | _, _, .nil, ne => absurd rfl ne
  | _, _, .cons head _, _ => by simp [Value.emptyFields, WholeValue.notEmpty head]
end

mutual
/-- A whole value can be read all the way down. -/
theorem WholeValue.initialized {prog : Program} : {t : Ty} → {v : Value} → WholeValue prog t v →
    v.initialized = true
  | _, _, .scalar typed => by cases typed <;> rfl
  | _, _, .struct _ fields => by simpa [Value.initialized] using WholeFields.initialized fields

/-- Whole fields can be read all the way down. -/
theorem WholeFields.initialized {prog : Program} : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    WholeFields prog ds fs → Value.initializedFields fs = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
    simp [Value.initializedFields, WholeValue.initialized head, WholeFields.initialized tail]
end

/-- A scalar has a scalar type. -/
theorem ScalarValue.isScalar {t : Ty} {v : Value} (h : ScalarValue t v) : t = .int ∨ t = .bool := by
  cases h <;> simp

/-- A whole value of a scalar type is a scalar. -/
theorem WholeValue.toScalar {prog : Program} {t : Ty} {v : Value} (h : WholeValue prog t v)
    (scalar : t = .int ∨ t = .bool) : ScalarValue t v := by
  cases h with
  | scalar typed => exact typed
  | struct => rcases scalar with h | h <;> cases h

/-- The field `f` of whole fields that follow the declared fields `ds`
holds a whole value of the type that `ds` declares for it. -/
theorem WholeFields.lookup {prog : Program} {f : Name} {t : Ty} : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → WholeFields prog ds fs → (ds.find? (·.1 == f)).map (·.2) = some t →
    ∃ w, fs.lookup f = some w ∧ WholeValue prog t w
  | _, _, .nil, declared => by simp at declared
  | _, _, .cons (x := x) (v := v) head tail, declared => by
    by_cases eq : x = f
    · subst eq
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at declared
      subst declared
      exact ⟨v, by simp [List.lookup], head⟩
    · have ne : (x == f) = false := beq_false_of_ne eq
      have ne' : (f == x) = false := beq_false_of_ne (Ne.symm eq)
      simp only [List.find?_cons, ne] at declared
      obtain ⟨w, found, typed⟩ := WholeFields.lookup tail declared
      exact ⟨w, by simp [List.lookup, ne', found], typed⟩

/-- The types a path of fields leads to from the type `t`: each field is
one of its struct's declared fields, and the path ends at the type `u`. -/
inductive FieldPath (prog : Program) : Ty → List Step → Ty → Prop where
  | nil {t} : FieldPath prog t [] t
  | field {s sd f t u rest} (found : Check.Declares prog s sd) (declared : Check.declaredTy sd f = some t)
      (tail : FieldPath prog t rest u) : FieldPath prog (.struct s) (.field f :: rest) u

theorem FieldPath.only {prog : Program} {t u : Ty} {path : List Step} (typed : FieldPath prog t path u) :
    FieldsOnly path := by
  induction typed with
  | nil => exact fun _ mem => nomatch mem
  | field _ _ _ ih => exact fun s mem => (List.mem_cons.mp mem).elim (fun eq => ⟨_, eq⟩) (ih s)

/-- Following a path of fields from a whole value reaches a whole value of
the type the path leads to. -/
theorem WholeValue.part {prog : Program} {t u : Ty} {path : List Step} (typed : FieldPath prog t path u) :
    {v : Value} → WholeValue prog t v → ∃ w, v.part path = some w ∧ WholeValue prog u w := by
  induction typed with
  | nil => intro v h; exact ⟨v, rfl, h⟩
  | @field s sd f t u rest found declared tail ih =>
    intro v h
    cases h with
    | scalar typed => cases typed
    | struct found' fields =>
      cases found.unique found'
      obtain ⟨w, look, whole⟩ := fields.lookup (Check.declaredTy_some.mp declared).1
      obtain ⟨w', get, whole'⟩ := ih whole
      exact ⟨w', by simp [Value.part, look, get], whole'⟩

end MojoGrimoire.Soundness
