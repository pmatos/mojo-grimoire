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

/-- After a discarded copy the slots of each variable are the same, where no pointer in scope may
point to any variable. -/
theorem of_after (ctx : Ctx) (x : Name) (known : ctx.sl.anywhere = []) (p : Place) :
    (scopeAfter ctx.prog ctx.sl ctx.env (copyStmt x)).1.anywhere = [] ∧
      (scopeAfter ctx.prog ctx.sl ctx.env (copyStmt x)).1.of p = ctx.sl.of p := by
  simp only [scopeAfter, Slots.reach, Slots.past, anyHolders, known, List.filter_nil, List.flatMap_nil,
    List.append_nil, List.isEmpty_nil, ite_true, true_and]
  rfl

/-- A slot live after a block of copies, or one that the block copies, is
live before it, where no pointer in scope may point to any variable. -/
theorem lives (names : List Name) (after : List Place) (q : Place) : ∀ (ctx : Ctx), ctx.sl.anywhere = [] →
    (∀ x ∈ names, ctx.sl.of (.var x) = [.var x]) →
    q ∈ after ∨ (∃ x ∈ names, q = .var x) → q ∈ (elabBlockLive ctx (copies names) after).1 := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  induction names with
  | nil => intro ctx _ _ h; simpa [copies,elabBlockLive] using h
  | cons x xs ih =>
    intro ctx known direct h
    have root := direct x List.mem_cons_self
    have same := of_after ctx x known
    let next : Ctx := { ctx with sl := (scopeAfter ctx.prog ctx.sl ctx.env (copyStmt x)).1, env := ctx.env }
    have tail := ih next (same (.var x)).1 (fun y hy => (same _).2.trans (direct y (List.mem_cons_of_mem _ hy)))
    change q ∈ liveStmt ctx.prog ctx.sl ctx.env (copyStmt x) (elabBlockLive next (copies xs) after).1
    simp only [liveStmt, withHeld]
    apply mem_union_of_left
    by_cases isFirst : q = .var x
    · simp [discardUses,uses,root,indexUses,union,isFirst]
    · have later : q ∈ (elabBlockLive next (copies xs) after).1 := tail (by
        rcases h with h | ⟨y, hy, rfl⟩
        · exact .inl h
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd rfl isFirst
          · exact .inr ⟨y, hy, rfl⟩)
      simp [discardUses,uses,root,indexUses,union,isFirst,later]

theorem live_kept {ps t s} (r : Consumed ps s t) : t.live = s.live := by
  induction r with
  | done => rfl
  | next _ _ _ _ ih => exact ih
end MojoGrimoire.Check.CopySequence
