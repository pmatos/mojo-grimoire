import MojoGrimoireProofs.Soundness.StructElab

/-! Naming and destruction preserve the list values of the shared
fragment: a literal of scalar elements, or a method on a list of scalars
with an ordinary argument. Element assignment preserves the scalar index
and value when the scope owns nothing that needs a drop. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- A list local found in elaboration's type environment still has a
scalar element type. An absent name provides no method signature. -/
def ListLocalTypes (L : List Name) (env : TyEnv) : Prop :=
  ∀ x ∈ L, ∀ t, env.lookup x = some t → ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)

/-- A declaration preserves the types of known list locals if its own
type is a list of scalars when its name is a list name. -/
theorem ListLocalTypes.bind {L : List Name} {env : TyEnv} {x : Name} {t : Ty}
    (types : ListLocalTypes L env) (localList : x ∈ L → ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)) :
    ListLocalTypes L ((x, t) :: env) := by
  intro y member ty found
  by_cases name : y = x
  · subst y
    have same : t = ty := by simpa [List.lookup] using found
    exact same ▸ localList member
  · have other : env.lookup y = some ty := by simp [List.lookup, beq_eq_false_iff_ne.mpr name] at found; exact found
    exact types y member ty other

/-- A plain variable receiver is never consumed by a method call. -/
theorem consumedSlot_var (ctx : Ctx) (x name : Name) (n : Nat) (partsOnly : Bool) :
    consumedSlot ctx (.var x) name n partsOnly = [] := by
  dsimp only [consumedSlot]
  generalize (placeTyOf ctx.prog ctx.env (.var x)).bind
    (fun t => (Check.methodSig ctx.prog t name n).toOption.bind (·.self)) = self
  cases self <;> rfl

end MojoGrimoire.Soundness

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- On entry to a function, list names do not belong to its parameters. -/
theorem listLocalTypes_params {L : List Name} (params : List Param)
    (fresh : ∀ prm ∈ params, prm.name ∉ L) :
    ListLocalTypes L (params.map fun prm => (prm.name, prm.ty)) := by
  intro x list t present
  obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp present
  have named : (x, t) ∈ params.map fun prm => (prm.name, prm.ty) := by
    rw [split]
    simp
  obtain ⟨prm, here, equal⟩ := List.mem_map.mp named
  have same : prm.name = x := congrArg Prod.fst equal
  exact False.elim (fresh prm here (by rwa [same]))

/-- The suffix's type environment keeps the list-local classification
after a statement that binds no list name with `ref`. -/
theorem ListLocalTypes.scopeAfter {L : List Name} {env : TyEnv} (types : ListLocalTypes L env)
    (prog : Program) (slots : Slots) (s : Stmt)
    (refs : ∀ x e, s = .refDecl x e → x ∉ L)
    (declares : ∀ x t init, s = .decl x t init → x ∈ L → ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)) :
    ListLocalTypes L (Elab.scopeAfter prog slots env s).2 := by
  cases s with
  | decl x t init => exact types.bind (declares x t init rfl)
  | refDecl x e =>
    simp only [Elab.scopeAfter]
    cases (refSlots prog slots env e).2 with
    | some t => exact types.bind fun inL => absurd inL (refs x e rfl)
    | none => exact types
  | _ => exact types

end MojoGrimoire.Soundness
