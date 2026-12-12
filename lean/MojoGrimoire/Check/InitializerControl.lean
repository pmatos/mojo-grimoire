import MojoGrimoire.Check.InitializerEntry
import MojoGrimoire.Check.InitializerAssign
import MojoGrimoire.Check.KeepNames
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
      last.live = mid.live ∧ (mid.vars.length = s.vars.length → last = mid) := by
  rw [checkScope, bind_value (show (get : CheckM State).run s = .ok (s, s) from rfl)] at ok
  obtain ⟨⟨⟩, mid, ran, done⟩ := bind_success ok
  refine ⟨mid, ran, ?_⟩
  rw [endScope, bind_value (show (get : CheckM State).run mid = .ok (mid, mid) from rfl)] at done
  dsimp only at done
  constructor
  · split at done
    · obtain ⟨_, _, _, set⟩ := bind_success done
      cases set
      rfl
    · simp [StateT.run_set] at done
      cases done
      rfl
  intro len
  split at done <;>
    simp [len, StateT.run_set, List.filter_eq_self.mpr] at done <;>
    cases done <;> rfl

/-- Both branches start with the bindings left by the condition.
Events and loop edges accumulate in program order. -/
theorem checkStmt_if (ok : (checkStmt prog fd (.ifElse c yes no)).run s = .ok ((), last)) :
    ∃ t a b, (checkCond prog c).run s = .ok ((), t) ∧
      (checkScope prog fd yes).run (t.taking c true) = .ok ((), a) ∧
      (checkScope prog fd no).run {t.taking c false with events := a.events, breaks := a.breaks, continues := a.continues}
        = .ok ((), b) ∧
      last = {joinStates a b with events := b.events, breaks := b.breaks, continues := b.continues} := by
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have restore (a b : State) : (restoreKeeping a).run b =
      .ok ((), {a with events := b.events, breaks := b.breaks, continues := b.continues}) := rfl
  rw [checkStmt] at ok
  obtain ⟨⟨⟩, t, test, rest⟩ := bind_success ok
  rw [bind_value (getState t), bind_value (StateT.run_set _ _)] at rest
  obtain ⟨⟨⟩, a, left, rest⟩ := bind_success rest
  rw [bind_value (getState a), bind_value (restore (t.taking c false) a)] at rest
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

/-- Only an arm that can reach the join contributes its pending paths. -/
theorem joinStates_deadLeft {a b : State} (dead : a.live = false) : joinStates a b = b := by
  simp [joinStates, dead]

theorem joinStates_deadRight {a b : State} (alive : a.live = true) (dead : b.live = false) :
    joinStates a b = a := by
  simp [joinStates, alive, dead]

/-- Joining identical parameters changes only the final receiver record. -/
theorem join_last (merge : VarState → VarState → VarState) (same : ∀ a, merge a a = a)
    (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith merge (vs ++ [w]) = vs ++ [merge v w] := by
  induction vs with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, List.zipWith_cons_cons, same, ih]

/-- Branches combine the pending paths as well as the held parts. -/
theorem branch_last (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith (fun a b => {joinMay a b with uninit := joinUninit a.uninit b.uninit})
        (vs ++ [w]) = vs ++ [{joinMay v w with uninit := joinUninit v.uninit w.uninit}] := by
  apply join_last
  intro a
  simp [Untouched.joinMay_self, Untouched.joinUninit_of_subset _ _ (fun _ h => h)]

/-- A loop retains the pending paths at entry. -/
theorem loop_last (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith joinMay (vs ++ [w]) = vs ++ [joinMay v w] :=
  join_last _ Untouched.joinMay_self vs v w

/-- The state comparison tests all the variable records. -/
theorem vars_beq {a b : State} (same : (a == b) = true) : (a.vars == b.vars) = true := by
  exact (Bool.and_eq_true_iff.mp same).1

/-- A stable head preserves the receiver record at the end of the list. -/
theorem loop_stable {vs : List VarState} {v w : VarState}
    (same : (((vs ++ [v]).zipWith joinMay (vs ++ [w])) == (vs ++ [v])) = true) :
    joinMay v w = v := by
  rw [loop_last] at same
  induction vs with
  | cons a vs ih =>
    simp only [List.cons_append, List.cons_beq_cons, Bool.and_eq_true] at same
    exact ih same.2
  | nil =>
    have eq : (joinMay v w == v) = true := by simpa using same
    have parts := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp eq).2).2).2).2
    simp only [Bool.and_eq_true] at parts
    obtain ⟨moved, held, touched, pieces⟩ := parts
    unfold joinMay
    rw [show union v.moved w.moved = v.moved from eq_of_beq moved,
      show joinUninit v.held w.held = v.held from eq_of_beq held,
      show union v.touched w.touched = v.touched from eq_of_beq touched,
      show union v.pieces w.pieces = v.pieces from eq_of_beq pieces]

/-- A loop without its own exits checks the condition and body from
entry. If a changed loop head is revisited, it checks both again. -/
theorem checkStmt_while (free : blockOwnExits body = false)
    (ok : (checkStmt prog fd (.whileLoop c body)).run s = .ok ((), last)) :
    ∃ t a, (checkCond prog c).run s = .ok ((), t) ∧
      (checkScope prog fd body).run (t.taking c true) = .ok ((), a) ∧
      ((last = {t.taking c false with events := a.events} ∧
        (a.live = true → (s.vars.zipWith joinMay a.vars == s.vars) = true)) ∨
        a.live = true ∧ ∃ u b, (checkCond prog c).run {s with
          vars := s.vars.zipWith joinMay a.vars
          stale := union s.stale a.stale, interior := union s.interior a.interior} = .ok ((), u) ∧
          (checkScope prog fd body).run u = .ok ((), b) ∧
          last = {u.taking c false with events := a.events, vars := if b.live then u.vars.zipWith joinMay b.vars else u.vars}) := by
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have setState (a b : State) : (set a : CheckM PUnit).run b = .ok (.unit, a) := rfl
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (by simp [free]), bind_value (getState s)] at ok
  obtain ⟨⟨⟩, t, test, rest⟩ := bind_success ok
  rw [bind_value (getState t), bind_value (StateT.run_set _ _)] at rest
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
    refine .inr ⟨(Bool.and_eq_true_iff.mp ‹_ && _ = true›).1, u, b, again, second, ?_⟩
    split <;> rfl
  · rename_i stable
    rw [bind_value (setState t mid)] at rest
    cases rest
    refine .inl ⟨rfl, ?_⟩
    intro active
    simp [active, bne] at stable
    exact vars_beq stable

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

/-- The state after a bare return is unreachable. The exit test
applies to the state before control leaves the initializer. -/
theorem checkStmt_bareReturn (ok : (checkStmt prog fd (.ret none)).run s = .ok ((), last)) :
    last.live = false ∧ ∃ mid, (checkExit prog).run s = .ok ((), mid) := by
  simp [checkStmt, checkSimple] at ok
  split at ok <;> try cases ok
  split at ok <;> try cases ok
  obtain ⟨_, mid, ran, changed⟩ := bind_success ok
  cases changed
  exact ⟨rfl, mid, ran⟩

/-- A block has no loop exits of its own. It may still return. -/
def QuietBlock (b : List Stmt) : Prop :=
  exitOutside b = none ∧ blockOwnExits b = false

theorem QuietBlock.nil : QuietBlock [] := ⟨rfl, rfl⟩

theorem QuietBlock.ret (value : Option Expr) (rest : QuietBlock body) : QuietBlock (.ret value :: body) :=
  ⟨rfl, by simp [blockOwnExits, Stmt.ownExits, rest.2]⟩

theorem QuietBlock.assign {p : Place} {e : Expr} (rest : QuietBlock body) :
    QuietBlock (.assign p e :: body) :=
  ⟨(exitOutside_assignment _ _ _).trans rest.1, by simp [blockOwnExits, Stmt.ownExits, rest.2]⟩

theorem QuietBlock.branch (left : QuietBlock yes) (right : QuietBlock no) (rest : QuietBlock body) :
    QuietBlock (.ifElse c yes no :: body) := by
  refine ⟨?_, by simp [blockOwnExits, Stmt.ownExits, left.2, right.2, rest.2]⟩
  have arm {b} (quiet : QuietBlock b) : blockExitOutside b = (none, (blockExitOutside b).2) :=
    Prod.ext quiet.1 rfl
  have armFrom {b} (quiet : QuietBlock b) : blockExitFrom b false = (none, (blockExitOutside b).2) := arm quiet
  simp only [exitOutside, blockExitOutside_cons, stmtExitOutside, stmtExitFrom, armFrom left, armFrom right]
  cases canTake c true <;> cases canTake c false <;>
    cases (blockExitOutside yes).2 <;> cases (blockExitOutside no).2 <;> first | exact rest.1 | rfl

theorem QuietBlock.loop {tail : List Stmt} (rest : QuietBlock tail) :
    QuietBlock (.whileLoop c body :: tail) :=
  ⟨by
    simp only [exitOutside, blockExitOutside_cons, stmtExitOutside, stmtExitFrom]
    cases (!canTake c false && (blockExitFrom body true).1.isNone) <;> first | exact rest.1 | rfl,
    by simp [blockOwnExits, Stmt.ownExits, rest.2]⟩

open Untouched

/-- Validating a block that control cannot reach never makes its end reachable. -/
def StaysDead (prog : Program) (fd : FunDecl) (body : List Stmt) : Prop :=
  ∀ ⦃s last : State⦄, s.live = false → (checkBlock prog fd body).run s = .ok ((), last) → last.live = false

variable {tail : List Stmt}

theorem StaysDead.nil : StaysDead prog fd [] := by
  intro s last dead ok
  rw [checkBlock_nil] at ok
  cases ok
  exact dead

theorem StaysDead.scoped (inner : StaysDead prog fd body) (dead : s.live = false)
    (ok : (checkScope prog fd body).run s = .ok ((), last)) : last.live = false := by
  obtain ⟨_, ran, same, _⟩ := checkScope_block ok
  exact same.trans (inner dead ran)

/-- Even when validation visits a return after another return, its
final step marks the remainder of the block unreachable. -/
theorem StaysDead.ret (value : Option Expr) (rest : StaysDead prog fd tail) :
    StaysDead prog fd (.ret value :: tail) := by
  intro s last _ ok
  obtain ⟨mid, step, later⟩ := checkBlock_step ok
  refine rest ?_ later
  cases value with
  | none => exact (checkStmt_bareReturn step).1
  | some e =>
    simp only [checkStmt, checkSimple] at step
    repeat' first
      | (cases step; rfl)
      | (obtain ⟨_, _, _, step⟩ := bind_success step)
      | split at step

/-- A direct write with a plain source can change variable records,
but never changes reachability. -/
theorem checkAssign_live {p : Place} {e : Expr}
    (flat : splitPlace.indexed p = false) (target : plainPlace p = true)
    (source : plainExpr e = true) : Preserves State.live (checkAssign prog p e) := by
  obtain ⟨setter, binary⟩ := unindexedAssignment prog p e flat
  have checked := fun r l t a => ((exprKept prog e source).checked r l t a).live
  have indices := (checkIndices_vars prog (placeKept prog p target).indexed).live
  have changed := (changePlace_vars prog p).live
  have declaration (x : Name) : Preserves State.live (rejectDeclaration prog x e) :=
    fun s _ _ ok => absurd ok (rejectDeclaration_fails prog x e s _)
  have update (v : VarState) : Preserves State.live (setVar v) := by
    unfold setVar
    keep_steps
  cases p with
  | index => cases flat
  | transferred => cases target
  | var | field =>
    unfold checkAssign
    simp only [setter, binary, rejectSubscriptTarget, valueSubscript,
      plainExpr_listUnknown source, plainExpr_wrongIntLiteral source, Option.isSome_none,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
    keep_steps

theorem StaysDead.assign {p : Place} {e : Expr}
    (flat : splitPlace.indexed p = false) (target : plainPlace p = true)
    (source : plainExpr e = true) (rest : StaysDead prog fd tail) :
    StaysDead prog fd (.assign p e :: tail) := by
  intro s last dead ok
  obtain ⟨mid, step, later⟩ := checkBlock_assignment ok
  simp only [checkSimple] at step
  exact rest ((checkAssign_live flat target source _ _ _ step).trans dead) later

theorem StaysDead.branch (test : plainExpr c = true)
    (left : StaysDead prog fd yes) (right : StaysDead prog fd no) (rest : StaysDead prog fd tail) :
    StaysDead prog fd (.ifElse c yes no :: tail) := by
  intro s last dead ok
  obtain ⟨mid, step, later⟩ := checkBlock_step ok
  obtain ⟨t, a, b, cond, y, n, rfl⟩ := checkStmt_if step
  have start := ((checkCond_vars prog test).live _ _ _ cond).trans dead
  rw [joinStates_deadLeft (left.scoped (by simp [State.taking, start]) y)] at later
  exact rest (right.scoped (by simp [State.taking, start]) n) later

theorem StaysDead.loop (test : plainExpr c = true) (free : blockOwnExits body = false)
    (rest : StaysDead prog fd tail) : StaysDead prog fd (.whileLoop c body :: tail) := by
  intro s last dead ok
  obtain ⟨mid, step, later⟩ := checkBlock_step ok
  obtain ⟨t, a, cond, _, state⟩ := checkStmt_while free step
  have same := (checkCond_vars prog test).live
  refine rest ?_ later
  rcases state with ⟨rfl, _⟩ | ⟨_, _, _, again, _, rfl⟩
  · simp [State.taking, (same _ _ _ cond).trans dead]
  · simp [State.taking, (same _ _ _ again).trans dead]

end MojoGrimoire.Check
