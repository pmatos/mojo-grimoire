import MojoGrimoireProofs.Check.ElaborationDeinitEntry

/-!
A variable may end whole, after the destruction of an owned value, or
destroyed field by field, as `self` in a destructor or a `deinit`
parameter of a method (#842). The entry of a function drops whole owned
or mutable variables and the fields of its `deinit` parameters in any
order; each drop passes the checker, and when each whole variable dropped
is owned, every variable may still end afterwards (#919).
-/

namespace MojoGrimoire.Check.FunctionExitPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open SlotPreservation ElaborationFrame EntryPreservation ReceiverPreservation

/-- All variables may end whole, after destruction of an owned value, or
destroyed field by field. -/
inductive Complete : VarState → Prop where
  | present (x : Name) (ty : Ty) (access : Access) (ordinary : access ≠ .constructing) : Complete (whole x ty access)
  | consumed (x : Name) (ty : Ty) : Complete (vacant x ty [[]] .owned)
  | fieldwise (v : VarState) (ds : List Name) (fw : Fieldwise v ds) : Complete v

theorem complete_param (v : VarState) (complete : Complete v) (param : (v.access == .mutable) = true ∨ (v.access == .constructing) = true) :
    v.uninit = [] ∧ v.pieces = [] := by
  cases complete with
  | present x ty a _ => exact ⟨rfl,rfl⟩
  | consumed x ty => change false = true ∨ false = true at param; simp at param
  | fieldwise v ds fw => rw [fw.dying] at param; change false = true ∨ false = true at param; simp at param

theorem pure_forIn {α : Type} (ls : List α) (step : α → PUnit → CheckM (ForInStep PUnit))
    (ok : ∀ a ∈ ls, step a .unit = pure (.yield .unit)) :
    forIn ls PUnit.unit step = pure .unit := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons, ok _ List.mem_cons_self]
    exact ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))

def EndState (s : State) : Prop := ∀ v ∈ s.vars, Complete v

def OwnedReady (x : Name) (s : State) : Prop := ∃ t, visible x s = some (whole x t .owned)

/-- An owned variable is ready for destruction. -/
theorem OwnedReady.ready {x : Name} {s : State} (owned : OwnedReady x s) : Ready x s :=
  let ⟨t, seen⟩ := owned
  ⟨t, .owned, .inl rfl, seen⟩

/-- The structs of the program `p` declare the same fields in `env`. -/
def SameFields (p env : Program) : Prop :=
  ∀ s sd, findStruct p s = some sd → ∃ sd', findStruct env s = some sd' ∧ sd'.fields = sd.fields

theorem sameFields_refl (p : Program) : SameFields p p := fun _ sd found => ⟨sd, found, rfl⟩

/-- A slot that the entry of a function drops in the state `s`, given the
slots `ps` it drops: a whole owned or `mut` variable, or a field of a
variable that is destroyed field by field and still holds each of its
fields among `ps`. -/
def EntrySlot (p : Program) (s : State) (ps : List Place) (q : Place) : Prop :=
  (∃ x, q = .var x ∧ Ready x s) ∨
  ∃ x f v sd ds t, q = paramField x f ∧ visible x s = some v ∧ v.ty = .struct sd.name ∧
    findStruct p sd.name = some sd ∧ fieldTy sd f = some t ∧ Fieldwise v ds ∧
    ∀ g, paramField x g ∈ ps → g ∉ ds

theorem visible_access {x : Name} {s : State} {v : VarState} {ds : List Name} (ready : Ready x s)
    (seen : visible x s = some v) (fw : Fieldwise v ds) : False := by
  obtain ⟨t, access, own, found⟩ := ready
  rw [found] at seen
  cases seen
  rcases own with rfl | rfl <;> exact absurd fw.dying (by simp [whole])

theorem visible_moved {s : State} {before after : List VarState} {w : VarState} {x : Name}
    (skip : ∀ a ∈ before, (a.name == x) = false) (named : w.name = x) :
    visible x {s with vars := before ++ w :: after} = some w := by
  have empty : before.find? (·.name == x) = none := List.find?_eq_none.mpr (fun a mem => by simp [skip a mem])
  simp [visible, List.find?_append, empty, named]

end MojoGrimoire.Check.FunctionExitPreservation
