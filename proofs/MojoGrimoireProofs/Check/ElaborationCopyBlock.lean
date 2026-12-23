import MojoGrimoireProofs.Check.ElaborationOperationCleanup

/-!
Checking an arbitrary sequence of discarded copies of ordinary owned
roots on a reachable flow path. An earlier last-use release may empty
the corresponding binding. Every future use is live during the earlier
statement, so its original binding is available in the rewritten block.
The source and rewritten states need only agree on bindings used by the
sequence. Slots live after it remain available to the following code.
-/

namespace MojoGrimoire.Check.CopySequence
open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup

def copies (names : List Name) : List Stmt := names.map fun x => .discard (.copy (.var x))
abbrev copyStmt (x : Name) : Stmt := .discard (.copy (.var x))

/-- A block of copies assigns nothing, so it leaves the must-write set as
it found it. -/
theorem mustWrite_copies (sl : Slots) (names : List Name) (after : List Place) :
    mustWriteBlock sl (names.map fun x => .discard (.copy (.var x))) after = after := by
  induction names with
  | nil => rfl
  | cons x xs ih => simp [mustWriteBlock, mustWrite, union, ih]

theorem mem_union_of_left {a b : List Place} {q : Place} (h : q ∈ a) : q ∈ union a b := by
  unfold union
  exact List.mem_append_left _ h

/-- A slot live after a block of copies, or one that the block copies, is
live before it. -/
theorem lives (ctx : Ctx) (names : List Name) (after : List Place) (q : Place)
    (direct : ∀ x ∈ names, ctx.sl.of (.var x) = [.var x]) :
    q ∈ after ∨ (∃ x ∈ names, q = .var x) → q ∈ (elabBlockLive ctx (copies names) after).1 := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  induction names with
  | nil => intro h; simpa [copies,elabBlockLive] using h
  | cons x xs ih =>
    intro h
    have root := direct x List.mem_cons_self
    have tail := ih (fun y hy => direct y (List.mem_cons_of_mem _ hy))
    change q ∈ liveStmt ctx.prog ctx.sl ctx.env (copyStmt x) (elabBlockLive ctx (copies xs) after).1
    simp only [liveStmt, withHeld]
    apply mem_union_of_left
    by_cases isFirst : q = .var x
    · simp [uses,root,indexUses,union,isFirst]
    · have later : q ∈ (elabBlockLive ctx (copies xs) after).1 := tail (by
        rcases h with h | ⟨y, hy, rfl⟩
        · exact .inl h
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd rfl isFirst
          · exact .inr ⟨y, hy, rfl⟩)
      simp [uses,root,indexUses,union,isFirst,later]

theorem live_kept {ps t s} (r : Consumed ps s t) : t.live = s.live := by
  induction r with
  | done => rfl
  | next _ _ _ _ ih => exact ih
end MojoGrimoire.Check.CopySequence
