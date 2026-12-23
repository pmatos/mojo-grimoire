import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.ArgOrderFacts
import MojoGrimoireProofs.Check.ElaborationCallState

/-!
A reachable successful pass of a named, non-alias argument reads a whole
value. Every ordinary parameter convention preserves the state while
checking that operand, including mutable and reference parameters.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

theorem readonly_lookup (x : Name) : ReadOnly (lookup x) := by
  intro s out v run
  cases h : s.vars.find? (·.name == x) with
  | none => simp [lookup,findVar,h] at run; contradiction
  | some w =>
    rw [lookup_visible x s w h] at run
    injection run with same
    exact (congrArg Prod.snd same).symm

theorem readonly_mutable (x : Name) (fit : Fit) : ReadOnly (requireMutable (.var x) fit) := by
  unfold requireMutable
  apply (readonly_lookup _).bind
  intro value
  split <;> first | apply Preserves.pure | apply Preserves.throw

/-- A visible variable with its own storage record or parameter access, without a local alias to follow. -/
def ordinary (x : Name) (s : State) : Prop :=
  ∃ v, visible x s = some v ∧ ∀ os m sub tmp, v.access ≠ .alias os m sub tmp

def marks (xs : List Name) (n : Nat) : List (List Place × Nat) :=
  xs.map fun x => ([.var x],n)

theorem whole_owned (x : Name) (s : State) (whole : wholeBinding x s)
    (owned : (visible x s).any (·.access == .owned) = true) : Ready (.var x) s := by
  obtain ⟨v,seen,_,empty,moves,pieces⟩ := whole
  have access : v.access = .owned := by
    rw [seen] at owned
    change (v.access == .owned) = true at owned
    cases how : v.access <;> rw [how] at owned <;> first | rfl | contradiction
  obtain ⟨name,ty,access',uninit,moved,held,touched,pieces'⟩ := v
  simp only at access empty moves pieces
  subst access' uninit moved pieces'
  have nameEq : name = x := by
    have mem := List.find?_some seen
    simpa using mem
  subst name
  exact ⟨x,ty,held,touched,rfl,seen⟩

end MojoGrimoire.Check.CallInput
