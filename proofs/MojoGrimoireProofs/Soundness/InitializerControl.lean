import MojoGrimoireProofs.Check.InitializerControl
import MojoGrimoireProofs.Soundness.ScalarBlockCheck

/-!
The control flow of an initializer's body. An `if` checks each block from
the state its test leaves, where a literal test makes one of them
unreachable. A loop checks its body again when the first pass changed the
state at its head.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarStmtCheck

variable {prog : Program} {fd : FunDecl} {s last : Check.State} {c : Expr} {yes no body : List Stmt}

/-- What an `if` leaves where its blocks end in the states `a` and `b`. -/
def afterBranches (a b : Check.State) (k : ChangeLog) : Check.State :=
  {joinStates a {b with changes := k} with
    events := b.events, breaks := b.breaks, continues := b.continues, failures := b.failures, tries := b.tries}

/-- The state in which the second block of an `if` starts, after the first
one ended in the state `a`. -/
def secondStart (t a : Check.State) (c : Expr) : Check.State :=
  {t.taking c false with
    events := a.events, breaks := a.breaks, continues := a.continues, failures := a.failures, tries := a.tries}

/-- Both blocks of an `if` start with the variables that the test leaves. -/
theorem checkedIf (free : guardedHead c = false) (single : (c == casesHead) = false)
    (ok : (checkStmt prog fd (.ifElse c yes no)).run s = .ok ((), last)) :
    ∃ t a b k, (checkCond prog c).run s = .ok ((), t) ∧
      (checkScope prog fd yes).run (t.taking c true) = .ok ((), a) ∧
      (checkScope prog fd no).run (secondStart t a c) = .ok ((), b) ∧ last = afterBranches a b k := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t, t) := rfl
  have setTo (a b : Check.State) : (set a : CheckM Unit).run b = .ok ((), a) := rfl
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (show (guardedHead c = true) = False by simp [free]), single] at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  obtain ⟨⟨⟩, t, condition, rest⟩ := bind_ok ok
  rw [bindOk _ (get _), bindOk _ (setTo _ _)] at rest
  obtain ⟨⟨⟩, a, left, rest⟩ := bind_ok rest
  have restore : (restoreKeeping (t.taking c false)).run a = .ok ((), secondStart t a c) := rfl
  rw [bindOk _ (get a), bindOk _ restore] at rest
  obtain ⟨⟨⟩, b, right, rest⟩ := bind_ok rest
  rw [bindOk _ (get b)] at rest
  obtain ⟨⟨⟩, joined, ends, rest⟩ := bind_ok rest
  obtain ⟨eq, -⟩ := joinEndsReads prog a b b b.changes () joined ends
  generalize joined.changes = k at eq
  subst joined
  rw [bindOk _ (get _)] at rest
  change Except.ok (ε := CheckError) ((), afterBranches a b k) = _ at rest
  cases rest
  exact ⟨t, a, b, k, condition, left, right, rfl⟩

/-- The state at the head of a loop whose body ended in the state `a`. -/
def loopHead (s a : Check.State) : Check.State :=
  {s with vars := s.vars.zipWith joinMay a.vars, stale := union s.stale a.stale}

/-- A loop without exits of its own checks its test and its body from the
state at entry. Where that changes the head of the loop it checks both again. -/
theorem checkedLoop (free : blockOwnExits body = false)
    (ok : (checkStmt prog fd (.whileLoop c body)).run s = .ok ((), last)) :
    ∃ t a, (checkCond prog c).run s = .ok ((), t) ∧
      (checkScope prog fd body).run (t.taking c true) = .ok ((), a) ∧
      ((last = {({t with tries := a.tries} : Check.State).taking c false with events := a.events} ∧
        (a.live = true → s.vars.zipWith joinMay a.vars = s.vars)) ∨
        a.live = true ∧ ∃ u b, (checkCond prog c).run (loopHead s a) = .ok ((), u) ∧
          (checkScope prog fd body).run u = .ok ((), b) ∧
          last = {({u with vars := if b.live then u.vars.zipWith joinMay b.vars else u.vars,
                           tries := joinTries a.tries b.tries} : Check.State).taking c false with events := a.events}) := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t, t) := rfl
  have setTo (a b : Check.State) : (set a : CheckM Unit).run b = .ok ((), a) := rfl
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (show (blockOwnExits body = true) = False by simp [free]),
    bindOk _ (get s)] at ok
  obtain ⟨⟨⟩, t, test, rest⟩ := bind_ok ok
  rw [bindOk _ (get _), bindOk _ (setTo _ _)] at rest
  obtain ⟨⟨⟩, a, first, rest⟩ := bind_ok rest
  rw [bindOk _ (get a)] at rest
  obtain ⟨⟨⟩, guarded, -, rest⟩ := bind_ok rest
  refine ⟨t, a, test, first, ?_⟩
  change ((if (a.live && loopHead s a != s) = true then _ else _) : CheckM Unit).run guarded = _ at rest
  by_cases again : (a.live && loopHead s a != s) = true
  · rw [ite_eq_left again, bindOk _ (setTo _ _)] at rest
    obtain ⟨⟨⟩, u, second, rest⟩ := bind_ok rest
    rw [bindOk _ (get _)] at rest
    obtain ⟨⟨⟩, b, inner, rest⟩ := bind_ok rest
    rw [bindOk _ (get b)] at rest
    refine .inr ⟨(Bool.and_eq_true_iff.mp again).1, u, b, second, inner, ?_⟩
    cases live : b.live <;> rw [live] at rest <;> cases rest <;> rfl
  · rw [ite_eq_right again] at rest
    refine .inl ⟨?_, fun live => ?_⟩
    · cases rest
      rfl
    · simp only [live, Bool.true_and, bne, Bool.not_eq_true', Bool.not_eq_false] at again
      exact eqVarsOfBeq again

/-- A `return` with no `try` around it leaves the function: the code after
it is unreachable. -/
theorem leftBody {mid : Check.State} (alone : mid.tries = []) (ok : (leaveReturn prog).run mid = .ok ((), last)) :
    last = {mid with live := false, changes := last.changes} ∧ ∃ t, (checkExit prog).run mid = .ok ((), t) := by
  unfold leaveReturn at ok
  have get : (MonadState.get : CheckM State).run mid = .ok (mid, mid) := rfl
  rw [bindOk _ get] at ok
  simp only [alone, returnEdge] at ok
  obtain ⟨⟨⟩, mid', exit, done⟩ := bind_ok ok
  obtain ⟨eq, -⟩ := exitReads prog mid mid.changes () mid' exit
  cases done
  exact ⟨by rw [eq], mid', exit⟩

/-- A `return` without a value leaves the variables as they are. -/
theorem checkedBareReturn (origin : fd.origin = none) (alone : s.tries = [])
    (ok : (checkStmt prog fd (.ret none)).run s = .ok ((), last)) :
    last = {s with live := false, changes := last.changes} ∧ ∃ t, (checkExit prog).run s = .ok ((), t) := by
  rw [checkStmt] at ok
  · unfold checkSimple at ok
    cases none : fd.result == .noneType with
    | false =>
      simp only [none, Bool.false_eq_true, ite_false] at ok
      obtain ⟨_, _, h, _⟩ := bind_ok ok
      exact nomatch h
    | true =>
      simp only [none, ite_true, origin, Option.isSome_none, Bool.false_eq_true, ite_false] at ok
      exact leftBody alone ok
  all_goals simp

/-- At a reachable `return` or end the receiver has no part left without a value. -/
theorem exitComplete {v : VarState} {t : Check.State} (strict : Strict s)
    (mem : v ∈ s.vars) (out : v.access = .constructing) (ok : (checkExit prog).run s = .ok ((), t)) : v.uninit = [] := by
  have check : CheckReads (checkExit prog) s (fun _ => v.uninit = []) := by
    unfold checkExit flowCheck flowCheckAt
    apply CheckReads.bindGet
    intro c
    rw [ite_eq_left (by simp only [strict.1, strict.2]; rfl)]
    apply CheckReads.bindGet
    intro c'
    apply CheckReads.bind (P := fun _ => v.uninit = [])
    · refine (CheckReads.forIn_each (P := fun w : VarState => w.uninit = []) _ _ fun w _ => ?_).weaken
        fun _ all => all v (List.mem_append_right _ (List.mem_filter.mpr ⟨mem, by rw [out]; rfl⟩))
      dsimp only
      split
      · exact CheckReads.fail _
      · split
        · exact CheckReads.fail _
        · next whole =>
          refine CheckReads.pure _ ⟨rfl, ?_⟩
          cases parts : w.uninit with
          | nil => rfl
          | cons => simp [parts] at whole
    · intro _ whole
      refine CheckReads.bind (P := fun _ => True) (CheckReads.forIn_unit _ _ fun w _ => ?_) fun _ _ => CheckReads.pure _ whole
      split
      all_goals first
        | exact CheckReads.pure (post := fun _ => True) _ trivial
        | exact CheckReads.bind (endReads prog _ w) fun _ _ => CheckReads.pure (post := fun _ => True) _ trivial
  exact (check s.changes () t ok).2

end MojoGrimoire.Soundness
