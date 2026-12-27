import MojoGrimoireProofs.Check.EndBranches
import MojoGrimoireProofs.Soundness.InitializerControl
import MojoGrimoireProofs.Soundness.InitializerRun

/-!
The exit of each initializer block determines which field paths may still
be blank. The same records determine whether the receiver may be
replaced. The second pass through a loop matters when its first pass
makes the receiver unsafe to replace.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Each outgoing marker was covered at entry. -/
def PendingWithin (before after : List Path) : Prop :=
  ∀ p ∈ after, ∃ q ∈ before, q <+: p

/-- A checked initializer block keeps its receiver frame, whether or not
control reaches its end. Where control reaches its start, the block runs
from its entry record to its own outgoing one, and a return on the way
supplies a complete receiver. -/
def ValidInitializer (prog : Program) (fd : FunDecl) (name : Name) (ps : List Param)
    (fresh : Bool) (body : List Stmt) : Prop :=
  ∀ ⦃s last : Check.State⦄ ⦃v : VarState⦄, ReceiverFrame name ps s v → PartsLinked prog 0 v →
    (checkBlock prog fd body).run s = .ok ((), last) →
    last.live = (s.live && fallsBlock body) ∧ ∃ w, ReceiverFrame name ps last w ∧
      PartsLinked prog 0 w ∧ PendingWithin v.uninit w.uninit ∧
      (s.live = true → InitializerRuns prog name ps fresh v w last.live (initBody [] body))

variable {prog : Program} {fd : FunDecl} {name : Name} {ps : List Param} {fresh : Bool}
  {before after target : List Path} {s last : Check.State} {v : VarState}
  {c : Expr} {yes no body tail : List Stmt}

theorem PendingWithin.trans (first : PendingWithin before after) (next : PendingWithin after target) :
    PendingWithin before target := by
  intro p mem
  obtain ⟨q, hq, sub⟩ := next p mem
  obtain ⟨r, hr, up⟩ := first q hq
  exact ⟨r, hr, up.trans sub⟩

theorem PendingWithin.ready (within : PendingWithin before after) {t : Ty} {w : Value}
    (ready : ReceiverPathReady prog t after w) : ReceiverPathReady prog t before w := by
  refine ⟨ready.typed, ?_⟩
  intro q u path blank
  obtain ⟨p, mem, sub⟩ := ready.covered path blank
  obtain ⟨r, hr, up⟩ := within p mem
  exact ⟨r, hr, up.trans sub⟩

/-- There are no local bindings to discharge at the end of these blocks. -/
theorem ValidInitializer.scoped (valid : ValidInitializer prog fd name ps fresh body)
    (frame : ReceiverFrame name ps s v) (linked : PartsLinked prog 0 v)
    (scope : (checkScope prog fd body).run s = .ok ((), last)) :
    last.live = (s.live && fallsBlock body) ∧ ∃ w, ReceiverFrame name ps last w ∧
      PartsLinked prog 0 w ∧ PendingWithin v.uninit w.uninit ∧
      (s.live = true → InitializerRuns prog name ps fresh v w last.live (initBody [] body)) := by
  obtain ⟨mid, ran, -, same⟩ := checkScope_block scope
  obtain ⟨falls, w, final, changes⟩ := valid frame linked ran
  rw [same (by simp [frame.vars, final.vars])]
  exact ⟨falls, w, final, changes⟩

/-- A frame does not depend on reachability, nor on what a statement records
for the statements around it. -/
theorem ReceiverFrame.record {t : Check.State} (frame : ReceiverFrame name ps s v) (vars : t.vars = s.vars)
    (phase : t.phase = s.phase) (stage : t.stage = s.stage) (quiet : errorEdges t = errorEdges s) :
    ReceiverFrame name ps t v :=
  ⟨vars.trans frame.vars, frame.named, frame.typed, frame.out, phase.trans frame.flow, stage.trans frame.ending,
    frame.unique, quiet.trans frame.quiet, frame.views, frame.bare, frame.still⟩

/-- No clause is around the body, so none is after a statement of it. -/
theorem ReceiverFrame.alone (frame : ReceiverFrame name ps s v) : s.tries = [] := (errorEdges_quiet frame.quiet).2.1

/-- Two records of the receiver join to one with no part moved out. -/
theorem ReceiverFrame.joined {a : Check.State} {l : VarState} (frame : ReceiverFrame name ps s v)
    (other : ReceiverFrame name ps a l) : union v.moved l.moved = [] := by
  rw [frame.still, other.still]
  rfl

theorem ReceiverFrame.uncut {a : Check.State} {l : VarState} (frame : ReceiverFrame name ps s v)
    (other : ReceiverFrame name ps a l) : ∀ m ∈ union v.moved l.moved, 0 < m.length := by
  rw [frame.joined other]
  exact fun _ mem => nomatch mem

/-- Only arms reaching the join must leave the receiver ready there. -/
theorem joinedReceivers {a b : Check.State} {l r : VarState} {k : ChangeLog} {left right live : Bool}
    (yesFrame : ReceiverFrame name ps a l) (yesLinked : PartsLinked prog 0 l) (yesPaths : PendingWithin v.uninit l.uninit)
    (yesRun : left = true → InitializerRuns prog name ps fresh v l a.live yes)
    (noFrame : ReceiverFrame name ps b r) (noLinked : PartsLinked prog 0 r) (noPaths : PendingWithin v.uninit r.uninit)
    (noRun : right = true → InitializerRuns prog name ps fresh v r b.live no) (either : (a.live || b.live) = live) :
    (afterBranches a b k).live = live ∧ ∃ z, ReceiverFrame name ps (afterBranches a b k) z ∧
      PartsLinked prog 0 z ∧ PendingWithin v.uninit z.uninit ∧
      (left = true → InitializerRuns prog name ps fresh v z live yes) ∧
      (right = true → InitializerRuns prog name ps fresh v z live no) := by
  subst live
  cases ha : a.live with
  | false =>
    rw [ha] at yesRun
    have joined : afterBranches a b k = {b with changes := k} := by
      unfold afterBranches
      rw [joinStates_deadLeft ha (errorEdges_quiet yesFrame.quiet).2.2.2]
    rw [joined, Bool.false_or]
    exact ⟨rfl, r, noFrame.reset k, noLinked, noPaths, fun h => (yesRun h).dead, noRun⟩
  | true =>
    rw [ha] at yesRun
    cases hb : b.live with
    | false =>
      rw [hb] at noRun
      have joined : afterBranches a b k = {a with
          events := b.events, breaks := b.breaks, continues := b.continues, failures := b.failures, tries := b.tries} := by
        unfold afterBranches
        rw [joinStates_deadRight (b := {b with changes := k}) ha hb (errorEdges_quiet yesFrame.quiet).2.2.2]
      rw [joined, Bool.true_or]
      exact ⟨ha, l, yesFrame.record rfl rfl rfl (by simp [errorEdges, noFrame.alone, yesFrame.alone]), yesLinked,
        yesPaths, yesRun, fun h => (noRun h).dead⟩
    | true =>
      rw [hb] at noRun
      have ty := noFrame.typed.trans yesFrame.typed.symm
      unfold afterBranches
      rw [joinStates_live (b := {b with changes := k}) ha hb (errorEdges_quiet yesFrame.quiet).2.2.2
        (errorEdges_quiet noFrame.quiet).2.2.2, Bool.true_or]
      refine ⟨ha, _, ?_, yesLinked.join noLinked ty,
        fun p mem => (mem_joinUninit mem).elim (yesPaths p) (noPaths p),
        fun h => (yesRun h).weaken (fun _ => PendingWithin.ready (fun _ mem => joinUninit_covers_left mem))
          (mayEnd_join_left (w := r) yesLinked (yesFrame.uncut noFrame)),
        fun h => (noRun h).weaken (fun _ => PendingWithin.ready (fun _ mem => joinUninit_covers_right mem))
          (mayEnd_join_right noLinked ty (yesFrame.uncut noFrame))⟩
      refine ⟨?_, yesFrame.named, yesFrame.typed, yesFrame.out, yesFrame.flow,
        yesFrame.ending, yesFrame.unique, by simpa [errorEdges, noFrame.alone, yesFrame.alone] using yesFrame.quiet,
        yesFrame.views, yesFrame.bare, yesFrame.joined noFrame⟩
      simpa only [yesFrame.vars, noFrame.vars] using branch_last (ps.reverse.map paramState) l r

/-- What the statements of an initializer need from the program around it. -/
structure InitializerSetting (prog : Program) (ps : List Param) : Prop where
  ok : checkProgram prog = .ok ()
  fragment : OpFunctions prog
  noDeinit : NoDeinit prog
  structs : PlainStructs prog
  params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true

/-- An `if` checks its blocks from the state after the test. -/
theorem ValidInitializer.branch (setting : InitializerSetting prog ps)
    (condition : InitializerSource prog name ps fresh c .bool)
    (left : ValidInitializer prog fd name ps fresh yes) (right : ValidInitializer prog fd name ps fresh no)
    (later : ValidInitializer prog fd name ps false tail) :
    ValidInitializer prog fd name ps fresh (.ifElse c yes no :: tail) := by
  intro s last v frame linked block
  obtain ⟨guard, head⟩ := condition.unguarded
  obtain ⟨mid, step, rest⟩ := checkBlock_step (errorEdges_quiet frame.quiet).1 (errorEdges_quiet frame.quiet).2.2.2 (by simp [Stmt.refCalls, condition.refs]) block
  obtain ⟨t, a, b, k, test, y, n, rfl⟩ := checkedIf guard (notCases head) step
  obtain ⟨same, cond⟩ := condition.condition setting.ok setting.fragment setting.structs setting.params (frame.reset _) test
  generalize t.changes = c0 at same
  subst t
  have opened (t : Check.State) (same : t.phantom = s.phantom) (b : Bool) : t.taking c b = t.taken c b :=
    State.taking_eq (same.trans (errorEdges_quiet frame.quiet).2.2.2) condition.uncaught b
  simp only [opened] at y
  simp only [secondStart, opened] at n
  obtain ⟨liveYes, l, yesFrame, yesLinked, yesPaths, yesRun⟩ := left.scoped
    (by exact frame.record rfl rfl rfl rfl) linked y
  obtain ⟨liveNo, r, noFrame, noLinked, noPaths, noRun⟩ := right.scoped (v := v)
    (by exact frame.record rfl rfl rfl (by simp [errorEdges, State.taken, yesFrame.alone, frame.alone])) linked n
  change a.live = ((s.live && canTake c true) && fallsBlock yes) at liveYes
  change b.live = ((s.live && canTake c false) && fallsBlock no) at liveNo
  have either : (a.live || b.live) = (s.live && falls (.ifElse c yes no)) := by
    rw [liveYes, liveNo, falls, Bool.and_assoc, Bool.and_assoc, ← Bool.and_or_distrib_left]
  obtain ⟨liveJoin, z, joinFrame, joinLinked, within, leftRun, rightRun⟩ := joinedReceivers (k := k)
    yesFrame yesLinked yesPaths yesRun noFrame noLinked noPaths noRun either
  obtain ⟨ends, u, final, finalLinked, paths, run⟩ := later joinFrame joinLinked rest
  rw [liveJoin] at ends run
  refine ⟨by rw [ends, fallsBlock, Bool.and_assoc], u, final, finalLinked, within.trans paths, fun live => ?_⟩
  simp only [initBody]
  exact InitializerRuns.cons (fun active => run active)
    (execInitializerIf head (cond ⟨live, frame.flow⟩)
      (fun taken => leftRun (show (s.live && canTake c true) = true by rw [live, taken]; rfl))
      (fun taken => rightRun (show (s.live && canTake c false) = true by rw [live, taken]; rfl)))

/-- The record of the receiver after joining the head of a loop. -/
theorem ReceiverFrame.head {a : Check.State} {l : VarState} (frame : ReceiverFrame name ps s v)
    (back : ReceiverFrame name ps a l) : ReceiverFrame name ps (loopHead s a) (joinMay v l) :=
  ⟨by simpa only [loopHead, frame.vars, back.vars] using loop_last (ps.reverse.map paramState) v l,
    frame.named, frame.typed, frame.out, frame.flow, frame.ending, frame.unique, frame.quiet, frame.views, frame.bare,
    frame.joined back⟩

/-- Each iteration runs from the first joined head. If its lifetime
may end, the first pass already preserves that fact. Otherwise the
second pass has the right input and needs no lifetime fact on output. -/
theorem ValidInitializer.loop (setting : InitializerSetting prog ps)
    (condition : InitializerSource prog name ps false c .bool)
    (free : blockOwnExits body = false) (inner : ValidInitializer prog fd name ps false body)
    (later : ValidInitializer prog fd name ps false tail) :
    ValidInitializer prog fd name ps fresh (.whileLoop c body :: tail) := by
  intro s last v frame linked block
  obtain ⟨mid, step, rest⟩ := checkBlock_step (errorEdges_quiet frame.quiet).1 (errorEdges_quiet frame.quiet).2.2.2 (by simp [Stmt.refCalls, condition.refs]) block
  obtain ⟨t, a, test, first, endState⟩ := checkedLoop free step
  obtain ⟨same, cond⟩ := condition.condition setting.ok setting.fragment setting.structs setting.params (frame.reset _) test
  generalize t.changes = c0 at same
  subst t
  have opened (t : Check.State) (same : t.phantom = s.phantom) (b : Bool) : t.taking c b = t.taken c b :=
    State.taking_eq (same.trans (errorEdges_quiet frame.quiet).2.2.2) condition.uncaught b
  simp only [opened] at first
  obtain ⟨liveBody, l, firstFrame, firstLinked, within, run⟩ := inner.scoped (v := v)
    (by exact frame.record rfl rfl rfl rfl) linked first
  change a.live = ((s.live && canTake c true) && fallsBlock body) at liveBody
  have exit : mid.live = (s.live && canTake c false) ∧ ∃ w z, ReceiverFrame name ps mid w ∧ PartsLinked prog 0 w ∧
      w.uninit = z.uninit ∧ z.uninit = v.uninit ∧
      (ReceiverMayEnd prog w → ReceiverMayEnd prog z) ∧
      (ReceiverMayEnd prog z → ReceiverMayEnd prog v) ∧
      ((s.live && canTake c true) = true → InitializerRuns prog name ps false z z a.live (initBody [] body)) := by
    rcases endState with ⟨left, stable⟩ | ⟨active, u, b, again, second, left⟩
    · simp only [opened] at left
      subst left
      refine ⟨rfl, v, v, frame.record rfl rfl rfl (by simp [errorEdges, State.taken, firstFrame.alone, frame.alone]),
        linked, rfl, rfl, id, id, fun taken => ?_⟩
      have run := run taken
      cases active : a.live with
      | false => rw [active] at run; exact run.dead
      | true =>
        have same : joinMay v l = v := loop_stable (vs := ps.reverse.map paramState)
          (by simpa only [frame.vars, firstFrame.vars] using stable active)
        rw [active] at run
        exact run.weaken (fun _ => within.ready) fun permitted =>
          mayEnd_loop_right firstLinked (firstFrame.typed.trans frame.typed.symm) (frame.uncut firstFrame) within
            (show ReceiverMayEnd prog (joinMay v l) by rw [same]; exact permitted)
    have ty := firstFrame.typed.trans frame.typed.symm
    have joined := linked.joinMay firstLinked ty
    have headFrame := (frame.reset .empty).head firstFrame
    obtain ⟨same, -⟩ := condition.condition setting.ok setting.fragment setting.structs setting.params headFrame again
    generalize u.changes = c1 at same
    subst u
    simp only [opened, show ∀ x, (loopHead x a).phantom = x.phantom from fun _ => rfl] at left
    subst left
    obtain ⟨liveAgain, r, secondFrame, secondLinked, cover, rerun⟩ := inner.scoped (v := joinMay v l)
      (by exact headFrame.record rfl rfl rfl rfl) joined second
    change b.live = (s.live && fallsBlock body) at liveAgain
    have secondTy := secondFrame.typed.trans headFrame.typed.symm
    obtain ⟨taken, falls⟩ := Bool.and_eq_true_iff.mp (liveBody.symm.trans active)
    have alive : s.live = true := (Bool.and_eq_true_iff.mp taken).1
    have liveB : b.live = true := by rw [liveAgain, alive, falls]; rfl
    refine ⟨rfl, joinMay (joinMay v l) r, joinMay v l, ⟨?_, headFrame.named, headFrame.typed, headFrame.out,
        headFrame.flow, headFrame.ending, headFrame.unique,
        by simp [errorEdges, State.taken, firstFrame.alone, secondFrame.alone, joinTries, loopHead,
          (errorEdges_quiet frame.quiet).1, (errorEdges_quiet frame.quiet).2.2], headFrame.views, headFrame.bare,
        headFrame.joined secondFrame⟩,
      joined.joinMay secondLinked secondTy, rfl, rfl, mayEnd_loop_left (w := r) joined (headFrame.uncut secondFrame),
      mayEnd_loop_left (w := l) linked (frame.uncut firstFrame), fun _ => ?_⟩
    · simpa only [State.taken, liveB, headFrame.vars, secondFrame.vars, ite_true] using
        loop_last (ps.reverse.map paramState) (joinMay v l) r
    by_cases permit : ReceiverMayEnd prog (joinMay v l)
    · exact ((run taken).start (z := joinMay v l) rfl (fun _ => permit)).weaken (fun _ => within.ready)
        (mayEnd_loop_right firstLinked ty (frame.uncut firstFrame) within)
    · rw [active, ← liveB]
      exact (rerun alive).weaken (fun _ => cover.ready) (fun h => (permit h).elim)
  obtain ⟨liveEnd, w, z, endFrame, endLinked, wz, zv, endHead, headEntry, again⟩ := exit
  obtain ⟨ends, u, final, finalLinked, paths, steps⟩ := later endFrame endLinked rest
  rw [wz, zv] at paths
  rw [liveEnd] at ends steps
  refine ⟨by rw [ends, fallsBlock, falls, Bool.and_assoc], u, final, finalLinked, paths, fun live => ?_⟩
  simp only [initBody]
  refine InitializerRuns.cons (active := s.live && canTake c false) steps ?_
  intro n refs m env loc val calls input prior
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt, show (Stmt.whileLoop c (initBody [] body)).unmade? = none from rfl]
    apply Executes.nested 1
    apply Executes.nested 1
    have pre : InitializerInput prog name ps false z.uninit env loc val m.store := by
      rw [zv]
      exact {input with empty := by simp}
    have cond := cond ⟨live, frame.flow⟩
    rw [← zv] at cond
    apply (execInitializerWhile cond (fun taken => again (by rw [live, taken]; rfl)) (n + 1) refs calls
      pre (fun h => prior (headEntry h))).weaken
    rintro _ _ ⟨ended, post, safe⟩
    exact ⟨by rw [live, ended]; rfl, wz.symm ▸ post, fun x slot h => safe x slot (endHead h)⟩

end MojoGrimoire.Soundness
