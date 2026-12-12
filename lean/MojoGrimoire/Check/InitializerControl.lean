import MojoGrimoire.Check.InitializerEntry
import MojoGrimoire.Check.KeepBranches
import MojoGrimoire.Check.PartLists

/-!
The control-flow cases used when validating an initializer. The scope
rule isolates the block before local cleanup. The loop rule exposes
both passes when validation revisits a changed head.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core CallInput TypeCleanup

variable {prog : Program} {fd : FunDecl} {s last : State} {c : Expr} {yes no body : List Stmt}

/-- A condition validates its expression and requires a Boolean. -/
theorem checkCond_eq (prog : Program) (c : Expr) :
    checkCond prog c = (do
      let t ← checkExpr prog c
      if c matches .unary .truth _ then rejectFolded
      expect .bool t) := rfl

/-- No additional bindings means no local cleanup at scope exit. -/
theorem checkScope_block (ok : (checkScope prog fd body).run s = .ok ((), last)) :
    ∃ mid, (checkBlock prog fd body).run s = .ok ((), mid) ∧
      (mid.vars.length = s.vars.length → last = mid) := by
  rw [checkScope, bind_value (show (get : CheckM State).run s = .ok (s, s) from rfl)] at ok
  obtain ⟨⟨⟩, mid, ran, done⟩ := bind_success ok
  refine ⟨mid, ran, fun len => ?_⟩
  rw [endScope, bind_value (show (get : CheckM State).run mid = .ok (mid, mid) from rfl)] at done
  dsimp only at done
  split at done <;>
    simp [len, StateT.run_set, List.filter_eq_self.mpr] at done <;>
    cases done <;> rfl

/-- Both branches start with the bindings left by the condition.
Events and loop edges accumulate in program order. -/
theorem checkStmt_if (ok : (checkStmt prog fd (.ifElse c yes no)).run s = .ok ((), last)) :
    ∃ t a b, (checkCond prog c).run s = .ok ((), t) ∧
      (checkScope prog fd yes).run t = .ok ((), a) ∧
      (checkScope prog fd no).run {t with events := a.events, breaks := a.breaks, continues := a.continues}
        = .ok ((), b) ∧
      last = {joinStates a b with events := b.events, breaks := b.breaks, continues := b.continues} := by
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have restore (a b : State) : (restoreKeeping a).run b =
      .ok ((), {a with events := b.events, breaks := b.breaks, continues := b.continues}) := rfl
  rw [checkStmt] at ok
  obtain ⟨⟨⟩, t, test, rest⟩ := bind_success ok
  rw [bind_value (getState t)] at rest
  obtain ⟨⟨⟩, a, left, rest⟩ := bind_success rest
  rw [bind_value (getState a), bind_value (restore t a)] at rest
  obtain ⟨⟨⟩, b, right, rest⟩ := bind_success rest
  rw [bind_value (getState b), restore] at rest
  cases rest
  exact ⟨t, a, b, test, left, right, rfl⟩

/-- Two live branches combine pending paths, while a loop head retains
the pending paths from before the loop. -/
theorem joinStates_live {a b : State} (left : a.live = true) (right : b.live = true) :
    joinStates a b = {a with
      vars := a.vars.zipWith (fun v w => {joinMay v w with uninit := joinUninit v.uninit w.uninit}) b.vars
      stale := union a.stale b.stale
      interior := union a.interior b.interior} := by
  simp [joinStates, left, right]

/-- Joining identical parameters changes only the final receiver record. -/
theorem join_last (merge : VarState → VarState → VarState) (same : ∀ a, merge a a = a)
    (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith merge (vs ++ [w]) = vs ++ [merge v w] := by
  induction vs with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, List.zipWith_cons_cons, same, ih]

/-- At a branch join the pending paths of either arm count. -/
theorem branch_last (vs : List VarState) (v w : VarState) :
    ∃ u, (vs ++ [v]).zipWith (fun a b => {joinMay a b with uninit := joinUninit a.uninit b.uninit})
        (vs ++ [w]) = vs ++ [u] ∧ u.name = v.name ∧ u.ty = v.ty ∧ u.access = v.access ∧
        u.uninit = joinUninit v.uninit w.uninit := by
  refine ⟨_, join_last _ ?_ vs v w, rfl, rfl, rfl, rfl⟩
  intro a
  simp [Untouched.joinMay_self, Untouched.joinUninit_of_subset _ _ (fun _ h => h)]

/-- A loop join preserves the incoming pending paths. -/
theorem loop_last (vs : List VarState) (v w : VarState) :
    ∃ u, (vs ++ [v]).zipWith joinMay (vs ++ [w]) = vs ++ [u] ∧
        u.name = v.name ∧ u.ty = v.ty ∧ u.access = v.access ∧ u.uninit = v.uninit :=
  ⟨_, join_last _ Untouched.joinMay_self vs v w, rfl, rfl, rfl, rfl⟩

/-- A loop without its own exits checks the condition and body from
entry. If a changed loop head is revisited, it checks both again. -/
theorem checkStmt_while (free : blockOwnExits body = false)
    (ok : (checkStmt prog fd (.whileLoop c body)).run s = .ok ((), last)) :
    ∃ t a, (checkCond prog c).run s = .ok ((), t) ∧
      (checkScope prog fd body).run t = .ok ((), a) ∧
      (last = {t with events := a.events} ∨
        ∃ u b, (checkCond prog c).run {s with
          vars := s.vars.zipWith joinMay a.vars
          stale := union s.stale a.stale, interior := union s.interior a.interior} = .ok ((), u) ∧
          (checkScope prog fd body).run u = .ok ((), b) ∧
          last = {u with events := a.events, vars := if b.live then u.vars.zipWith joinMay b.vars else u.vars}) := by
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have setState (a b : State) : (set a : CheckM PUnit).run b = .ok (.unit, a) := rfl
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (by simp [free]), bind_value (getState s)] at ok
  obtain ⟨⟨⟩, t, test, rest⟩ := bind_success ok
  rw [bind_value (getState t)] at rest
  obtain ⟨⟨⟩, a, first, rest⟩ := bind_success rest
  rw [bind_value (getState a)] at rest
  obtain ⟨⟨⟩, mid, _, rest⟩ := bind_success rest
  refine ⟨t, a, test, first, ?_⟩
  dsimp only at rest
  split at rest
  · rw [bind_value (setState _ mid)] at rest
    obtain ⟨⟨⟩, u, again, rest⟩ := bind_success rest
    rw [bind_value (getState u)] at rest
    obtain ⟨⟨⟩, b, second, rest⟩ := bind_success rest
    rw [bind_value (getState b), bind_value (setState _ b)] at rest
    cases rest
    refine .inr ⟨u, b, again, second, ?_⟩
    split <;> rfl
  · rw [bind_value (setState t mid)] at rest
    cases rest
    exact .inl rfl

/-- Filling a part can remove or split a pending marker. It creates
no marker outside the previous pending paths. -/
theorem initPart_covered {parts : List Path} {t : Ty} {q p : Path}
    (mem : p ∈ initPart prog parts t q) : ∃ u ∈ parts, u <+: p := by
  unfold initPart at mem
  dsimp only at mem
  split at mem
  · exact ⟨p, (List.mem_filter.mp mem).1, List.prefix_refl _⟩
  · rename_i u found
    rcases List.mem_append.mp mem with kept | added
    · exact ⟨p, (List.mem_filter.mp (List.mem_of_mem_erase kept)).1, List.prefix_refl _⟩
    obtain ⟨tail, _, rfl⟩ := List.mem_map.mp added
    exact ⟨u, (List.mem_filter.mp (List.mem_of_find?_eq_some found)).1, List.prefix_append _ _⟩

/-- A block can reach its end without a loop exit. -/
def QuietBlock (b : List Stmt) : Prop :=
  blockExitOutside b = (none, false) ∧ blockOwnExits b = false

theorem QuietBlock.nil : QuietBlock [] := ⟨rfl, rfl⟩

theorem QuietBlock.assign {p : Place} {e : Expr} (rest : QuietBlock body) :
    QuietBlock (.assign p e :: body) := by
  simp [QuietBlock, blockExitOutside, stmtExitOutside, blockOwnExits, Stmt.ownExits, rest.1, rest.2]

theorem QuietBlock.branch (left : QuietBlock yes) (right : QuietBlock no) (rest : QuietBlock body) :
    QuietBlock (.ifElse c yes no :: body) := by
  simp [QuietBlock, blockExitOutside, stmtExitOutside, blockOwnExits, Stmt.ownExits,
    left.1, left.2, right.1, right.2, rest.1, rest.2]

theorem QuietBlock.loop {tail : List Stmt} (rest : QuietBlock tail) :
    QuietBlock (.whileLoop c body :: tail) := by
  simp [QuietBlock, blockExitOutside, stmtExitOutside, blockOwnExits, Stmt.ownExits, rest.1, rest.2]

theorem QuietBlock.outside (quiet : QuietBlock body) : exitOutside body = none := by
  rw [exitOutside, quiet.1]

end MojoGrimoire.Check
