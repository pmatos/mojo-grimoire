import MojoGrimoireProofs.Check.KeepStmt

/-!
The simple statements of plain operands keep what `Steady` observes, but
for the variable they write: an expression statement, a `print`, an
assignment of a variable, and, in a function with no origin, a `return`. A declaration with a plain
initializer, or a literal of plain elements, keeps every record before it
adds its own.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- A literal of a list type whose elements are plain. -/
def plainLiteral : Expr → Bool
  | .list (.list _) es => plainArgs es
  | _ => false

/-- An initializer that is plain or a literal of plain elements. -/
def plainInit : Option Expr → Bool
  | none => true
  | some e => plainExpr e || plainLiteral e

theorem plainExpr_wrongIntLiteral {e : Expr} (plain : plainExpr e = true) : wrongIntLiteral e = none := by
  cases e <;> first | rfl | simp [plainExpr] at plain

theorem plainExpr_listUnknown {e : Expr} (plain : plainExpr e = true) : listUnknown e = false := by
  cases e <;> first | rfl | simp [plainExpr] at plain

/-- A check that sets a state, reads, and sets back the state it read. -/
theorem Preserves.setAround {α β view : Type} {observe : State → view} (f : State → State) (act : CheckM α)
    (cont : PUnit → CheckM β) (tail : ∀ u, Preserves observe (cont u)) :
    Preserves observe (get >>= fun s => set (f s) >>= fun _ => act >>= fun _ => set s >>= cont) := by
  intro s out b run
  obtain ⟨_, _, got, rest⟩ := bind_success run
  cases got
  obtain ⟨_, _, _, rest⟩ := bind_success rest
  obtain ⟨_, _, _, rest⟩ := bind_success rest
  obtain ⟨_, _, set, last⟩ := bind_success rest
  cases set
  exact tail _ _ _ _ last

macro_rules | `(tactic| keep_bind_leaf) => `(tactic| ((with_reducible apply Preserves.setAround) <;> intros))

theorem Preserves.discard {α view : Type} {observe : State → view} {act : CheckM α}
    (kept : Preserves observe act) : Preserves observe (discard act) := by
  have unfolded : (Functor.discard act : CheckM PUnit) = act >>= fun _ => pure PUnit.unit := by
    simp only [Functor.discard, map_const, Function.comp_apply, bind_pure_comp]
  rw [unfolded]
  exact kept.bind fun _ => Preserves.pure _

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply Preserves.discard)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locateReads_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (checkSetter_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible rfl)

end MojoGrimoire.Check.Untouched
