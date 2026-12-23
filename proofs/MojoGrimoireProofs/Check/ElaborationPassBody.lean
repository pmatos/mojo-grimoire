import MojoGrimoireProofs.Check.ElaborationEmptyBody
import MojoGrimoireProofs.Check.EnvCases

/-!
Any sequence of source `pass` statements has the same lifetime obligations
as an empty body. In the explicit program, the unused owned parameters end
first, then each pass clears the transient record of operand changes. The
complete type or flow verdict, including missing returns, is preserved.
-/

namespace MojoGrimoire.Check.PassBodyPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open SlotPreservation ElaborationFrame EntryPreservation FunctionExitPreservation

abbrev passes (n : Nat) := List.replicate n Stmt.pass

theorem check_pass (p : Program) (fd : FunDecl) : checkStmt p fd .pass = pure () := by
  rw [checkStmt]
  · rfl
  · intro _ _ _ a; cases a
  · intro _ _ a; cases a

theorem append_blocks (p : Program) (fd : FunDecl) (xs ys : List Stmt) :
   checkBlock p fd (xs ++ ys) = (checkBlock p fd xs >>= fun _ => checkBlock p fd ys) := by
  induction xs with
  | nil => simp only [List.nil_append,checkBlock,pure_bind]
  | cons a xs ih => simp only [List.cons_append,checkBlock,ih,bind_assoc]

theorem temp_passes (p : Program) (env : TyEnv) (k n : Nat) : tempBlock p env k (passes n) = (passes n,k) := by
  induction n with
  | zero => simp [passes,tempBlock]
  | succ n ih => simp only [passes,List.replicate_succ,tempBlock,tempStmt,scopeAfter]; rw [ih]; rfl

theorem declared_passes (n : Nat) : declaredBlock (passes n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [passes,List.replicate_succ,declaredBlock,declared]; rw [ih]; rfl

theorem live_passes (ctx : Ctx) (n : Nat) (after : List Place) : elabBlockLive ctx (passes n) after = (after,passes n) := by
  induction n with
  | zero => simp [passes,elabBlockLive]
  | succ n ih =>
    simp only [passes,List.replicate_succ,elabBlockLive,elabStmtLive,scopeAfter]
    change (liveStmt ctx.prog ctx.sl ctx.env .pass (elabBlockLive ctx (passes n) after).1,
      [Stmt.pass] ++ (elabBlockLive ctx (passes n) after).2) = _
    rw [ih];rfl

/-- Skipping the entry drop of the out result runs through a block of
`pass` statements unchanged. -/
theorem skipEntry_append_passes (r : Name) (d : List Stmt) (n : Nat) :
    skipEntry r (d ++ passes n) = skipEntry r d ++ passes n := by
  induction d generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => rfl
  | cons s rest ih =>
    cases s with
    | drop p =>
      simp only [List.cons_append, skipEntry]
      split <;> simp [ih]
    | _ => rfl

def NormalExit (p : Program) (fd : FunDecl) (s : State) : Prop :=
    ∃ t, (checkBlock p fd fd.body).run s = .ok ((),t) ∧ t.live = true ∧ t.events = [] ∧ EndState t

theorem mem_skipEntry (r : Name) (b : List Stmt) {s : Stmt} (h : s ∈ skipEntry r b) : s ∈ b := by
  fun_induction skipEntry r b <;> simp_all
  rcases h with h | h
  · exact .inl h
  · rename_i ih; exact .inr (ih h)

/-- `pass` statements hold no `break`, `continue` or `return`. -/
theorem quiet_pass_list (n : Nat) : ∀ s ∈ passes n, stmtExitOutside s = (none, false) := by
  intro s mem
  rw [List.eq_of_mem_replicate mem]; rfl

/-- Drops hold no `break`, `continue` or `return`. -/
theorem quiet_drops (owned d : List Place) (ifPresent : Place → Bool) :
    ∀ s ∈ drops owned d ifPresent, stmtExitOutside s = (none, false) := by
  intro s mem
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp mem
  split <;> rfl

/-- The explicit form of an empty body only destroys values. -/
theorem quiet_elabBody_nil (p : Program) (sl : Slots) (env : TyEnv) (params entry : List Place) :
    ∀ s ∈ elabBody p sl env params [] entry, stmtExitOutside s = (none, false) := by
  intro s mem
  simp only [elabBody_live, elabBlockLive, List.append_nil] at mem
  exact quiet_drops _ _ _ s mem

end MojoGrimoire.Check.PassBodyPreservation
