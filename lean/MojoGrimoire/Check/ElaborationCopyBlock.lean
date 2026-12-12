import MojoGrimoire.Check.ElaborationRootOperand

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

theorem single (prog : Program) (sig : FunDecl) (s : State) (x : Name) :
    (checkBlock prog sig [copyStmt x]).run s =
      ((checkExprAs prog true (.copy (.var x))).run {s with changes := .empty}).bind (fun pair => .ok ((),pair.2)) := by
  rw [checkBlock_singleton,checkStmt.eq_3 _ _ _ (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)]
  rfl

theorem same_copy (terms : Program) (sig : FunDecl) (a b out : State) (x : Name) (v : VarState)
    (foundA : visible x a = some v) (foundB : visible x b = some v) (owned : v.access = .owned)
    (fa : a.phase = .flow) (fb : b.phase = .flow) (la : a.live = true) (lb : b.live = true)
    (accepted : (checkBlock terms sig [copyStmt x]).run a = .ok ((),out)) :
    out = {a with changes := .empty} ∧ (checkBlock terms sig [copyStmt x]).run b = .ok ((),{b with changes := .empty}) := by
  rw [single,copy_verdict terms {a with changes := .empty} x v true none foundA owned fa la] at accepted
  rw [single,copy_verdict terms {b with changes := .empty} x v true none foundB owned fb lb]
  split at accepted <;> rename_i h₁
  · contradiction
  · rw [ite_eq_right h₁]
    split at accepted <;> rename_i h₂
    · contradiction
    · rw [ite_eq_right h₂]
      split at accepted <;> rename_i h₃
      · split at accepted <;> contradiction
      · rw [ite_eq_right h₃]
        change Except.ok (ε := CheckError) ((),{a with changes := .empty}) = .ok ((),out) at accepted
        injection accepted with pair
        exact ⟨(congrArg Prod.snd pair).symm,rfl⟩

theorem live_kept {ps t s} (r : Consumed ps s t) : t.live = s.live := by
  induction r with
  | done => rfl
  | next _ _ _ _ ih => exact ih

/-- Check the actual transformed block and preserve the binding of each
live-after root. Any variable may appear repeatedly in the source list. -/
theorem checked (ctx : Ctx) (terms : Program) (sig : FunDecl) (names : List Name) (after : List Place)
    (a b result : State) (unique : ctx.owned.Nodup)
    (frame : ∀ x ∈ names, ∃ v, visible x a = some v ∧ visible x b = some v ∧ v.access = .owned ∧ ctx.sl.of (.var x) = [.var x])
    (fa : a.phase = .flow) (fb : b.phase = .flow) (la : a.live = true) (lb : b.live = true)
    (source : (checkBlock terms sig (copies names)).run a = .ok ((),result)) :
    ∃ out, (checkBlock terms sig (elabBlock ctx (copies names) after)).run b = .ok ((),out) ∧ out.phase = b.phase ∧
      out.live = b.live ∧ ∀ x, .var x ∈ after → visible x out = visible x b := by
  induction names generalizing a b result with
  | nil => exact ⟨b,by simp [copies,elabBlock,elabBlockLive,checkBlock_nil]; rfl,rfl,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    let tail := elabBlockLive ctx (copies xs) after
    obtain ⟨v,seenA,seenB,owned,direct⟩ := frame x List.mem_cons_self
    change (checkBlock terms sig ([copyStmt x] ++ copies xs)).run a = _ at source
    rw [checkBlock_append,StateT.run_bind] at source
    cases headRun : (checkBlock terms sig [copyStmt x]).run a with
    | error err => rw [headRun] at source; contradiction
    | ok pair =>
      obtain ⟨_,srcMid⟩ := pair
      rw [headRun] at source
      obtain ⟨srcStable,copyB⟩ := same_copy terms sig a b srcMid x v seenA seenB owned fa fb la lb headRun
      obtain ⟨next,changed,headValid⟩ := checked_discard_copy ctx terms sig x tail.1 b {b with changes := .empty}
        direct unique v seenB owned fb lb copyB
      have normally (y) (mem : y ∈ xs) := (frame y (List.mem_cons_of_mem _ mem)).choose_spec.2.2.2
      have survives (y) (needed : Place.var y ∈ tail.1) : visible y next = visible y b := by
        apply changed.keeps
        intro killed
        exact (mem_copy_drops ctx x tail.1 _ direct).mp killed |>.2.2 needed
      have restFrame (y) (mem : y ∈ xs) : ∃ w, visible y srcMid = some w ∧ visible y next = some w ∧ w.access = .owned ∧ ctx.sl.of (.var y) = [.var y] := by
        obtain ⟨w,orig,low,own,norm⟩ := frame y (List.mem_cons_of_mem _ mem)
        have needed := lives ctx xs after (.var y) normally (.inr ⟨y,mem,rfl⟩)
        exact ⟨w,srcStable ▸ orig,(survives y needed).trans low,own,norm⟩
      obtain ⟨out,restOk,preservePhase,preserveLive,keepAfter⟩ := ih srcMid next result restFrame
        (srcStable ▸ fa) (changed.phase.trans fb) (srcStable ▸ la) ((live_kept changed).trans lb) source
      have compiled : elabBlock ctx (copies (x :: xs)) after = elabStmt ctx (copyStmt x) tail.1 ++ tail.2 := by
        simp [copies,elabBlock,elabBlockLive,elabStmt,elabStmtLive,elabExpr,elabPlace,
          scopeAfter,tail,copyStmt,bareDecl,mustWrite_copies]
      refine ⟨out,?_,preservePhase.trans changed.phase,preserveLive.trans (live_kept (s := {b with changes := .empty}) changed),?_⟩
      · rw [compiled,checkBlock_append,StateT.run_bind,headValid]
        exact restOk
      · intro y hy
        exact (keepAfter y hy).trans (survives y (lives ctx xs after (.var y) normally (.inl hy)))
end MojoGrimoire.Check.CopySequence
