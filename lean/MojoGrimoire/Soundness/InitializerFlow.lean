import MojoGrimoire.Soundness.InitializerRun

/-!
The exit of each initializer block determines which field paths may still
be blank. Only arms reaching a join contribute pending paths. Writes only remove
or split pending paths, so the first pass through a loop suffices to prove
the invariant for every iteration, even if a second pass updates the
other parts of the validation state.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Each outgoing marker was covered at entry. -/
def PendingWithin (before after : List Path) : Prop :=
  ∀ p ∈ after, ∃ q ∈ before, q <+: p

/-- A checked initializer block keeps its receiver frame if it falls
through. A return must instead supply a complete receiver. -/
def ValidInitializer (prog : Program) (fd : FunDecl) (name : Name) (ps : List Param)
    (fresh : Bool) (body : List Stmt) : Prop :=
  ∀ ⦃s last : Check.State⦄ ⦃v : VarState⦄, ReceiverFrame name ps s v →
    (checkBlock prog fd body).run s = .ok ((), last) →
    last.live = fallsBlock body ∧ ∃ w, (last.live = true → ReceiverFrame name ps last w) ∧
      PendingWithin v.uninit w.uninit ∧ InitializerRuns prog name ps fresh v.uninit w.uninit last.live body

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
    (frame : ReceiverFrame name ps s v) (scope : (checkScope prog fd body).run s = .ok ((), last)) :
    last.live = fallsBlock body ∧ ∃ w, (last.live = true → ReceiverFrame name ps last w) ∧
      PendingWithin v.uninit w.uninit ∧ InitializerRuns prog name ps fresh v.uninit w.uninit last.live body := by
  obtain ⟨mid, ran, live, same⟩ := checkScope_block scope
  obtain ⟨falls, w, out, changes⟩ := valid frame ran
  rw [live]
  refine ⟨falls, w, ?_, changes⟩
  intro active
  have final := out active
  rw [same (by simp [frame.vars, final.vars])]
  exact final

/-- Only arms reaching the join must leave the receiver ready there. -/
theorem ValidInitializer.branch (ok : checkProgram prog = .ok ())
    (condition : InitializerSource prog name ps fresh c .bool)
    (left : ValidInitializer prog fd name ps fresh yes) (right : ValidInitializer prog fd name ps fresh no)
    (later : ValidInitializer prog fd name ps false tail)
    (reachable : (fallsBlock yes || fallsBlock no) = false → tail = []) :
    ValidInitializer prog fd name ps fresh (.ifElse c yes no :: tail) := by
  intro s last v frame block
  obtain ⟨mid, step, rest⟩ := checkBlock_step block
  obtain ⟨t, a, b, test, y, n, rfl⟩ := checkStmt_if step
  obtain ⟨start, cond⟩ := condition.condition ok frame.reset test
  obtain ⟨fallYes, l, yesFrame, yesPaths, yesRun⟩ := left.scoped start y
  obtain ⟨fallNo, r, noFrame, noPaths, noRun⟩ := right.scoped
    (v := v) (by exact ⟨start.vars, start.named, start.typed, start.out, start.strict,
      start.ending, start.unique, start.quiet⟩) n
  have joined : ∃ z, ((a.live || b.live) = true → ReceiverFrame name ps (joinStates a b) z) ∧
      PendingWithin v.uninit z.uninit ∧
      InitializerRuns prog name ps fresh v.uninit z.uninit (a.live || b.live) yes ∧
      InitializerRuns prog name ps fresh v.uninit z.uninit (a.live || b.live) no := by
    cases ha : a.live with
    | false =>
      rw [joinStates_deadLeft ha, Bool.false_or]
      rw [ha] at yesRun
      exact ⟨r, noFrame, noPaths, yesRun.dead, noRun⟩
    | true =>
      rw [ha] at yesRun
      cases hb : b.live with
      | false =>
        rw [joinStates_deadRight ha hb, Bool.true_or]
        rw [hb] at noRun
        exact ⟨l, fun _ => yesFrame ha, yesPaths, yesRun, noRun.dead⟩
      | true =>
        rw [joinStates_live ha hb, Bool.true_or]
        rw [hb] at noRun
        have leftFrame := yesFrame ha
        have rightFrame := noFrame hb
        obtain ⟨z, vars, named, typed, out, pending⟩ := branch_last (ps.reverse.map paramState) l r
        refine ⟨z, fun _ => ⟨by simpa only [leftFrame.vars, rightFrame.vars] using vars,
          named.trans leftFrame.named, typed.trans leftFrame.typed, out.trans leftFrame.out,
          leftFrame.strict, leftFrame.ending, frame.unique, leftFrame.quiet⟩, ?_⟩
        rw [pending]
        exact ⟨fun p mem => (mem_joinUninit mem).elim (yesPaths p) (noPaths p),
          yesRun.weaken fun _ => PendingWithin.ready (fun _ mem => joinUninit_covers_left mem),
          noRun.weaken fun _ => PendingWithin.ready (fun _ mem => joinUninit_covers_right mem)⟩
  obtain ⟨z, atJoin, within, leftRun, rightRun⟩ := joined
  simp only [fallsBlock, falls, ← fallYes, ← fallNo]
  cases active : (a.live || b.live) with
  | false =>
    have empty := reachable (by rw [← fallYes, ← fallNo, active])
    subst tail
    rw [checkBlock_nil] at rest
    cases rest
    obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp active
    rw [joinStates_deadLeft ha]
    rw [active] at leftRun rightRun
    exact ⟨hb, z, fun h => (by cases hb.symm.trans h), within,
      InitializerRuns.cons (active := false) (after := z.uninit)
        (fun h => by cases h) (execInitializerIf cond leftRun rightRun)⟩
  | true =>
    have ready := atJoin active
    obtain ⟨ends, u, final, paths, run⟩ := later (v := z)
      (by exact ⟨ready.vars, ready.named, ready.typed, ready.out, ready.strict,
        ready.ending, ready.unique, ready.quiet⟩) rest
    rw [active] at leftRun rightRun
    exact ⟨ends, u, final, within.trans paths,
      InitializerRuns.cons (active := true) (fun _ => run) (execInitializerIf cond leftRun rightRun)⟩

/-- The first loop check determines the pending paths at exit.
A second pass may combine more ownership information, still keeping
the pending paths from before the loop. -/
theorem ValidInitializer.loop (ok : checkProgram prog = .ok ())
    (condition : InitializerSource prog name ps false c .bool)
    (free : blockOwnExits body = false) (inner : ValidInitializer prog fd name ps false body)
    (later : ValidInitializer prog fd name ps false tail) :
    ValidInitializer prog fd name ps fresh (.whileLoop c body :: tail) := by
  intro s last v frame block
  obtain ⟨mid, step, rest⟩ := checkBlock_step block
  obtain ⟨t, a, test, first, endState⟩ := checkStmt_while free step
  obtain ⟨start, cond⟩ := condition.condition ok frame.reset test
  obtain ⟨firstFalls, l, firstFrame, within, run⟩ := inner.scoped start first
  have exit : ∃ w, ReceiverFrame name ps mid w ∧ w.uninit = v.uninit := by
    rcases endState with rfl | ⟨active, u, b, again, second, rfl⟩
    · exact ⟨v, ⟨start.vars, start.named, start.typed, start.out, start.strict,
        start.ending, start.unique, start.quiet⟩, rfl⟩
    have firstFrame := firstFrame active
    obtain ⟨z, vars, named, typed, out, pending⟩ := loop_last (ps.reverse.map paramState) v l
    obtain ⟨head, _⟩ := condition.condition ok (receiver := z)
      (by exact ⟨by simpa only [frame.vars, firstFrame.vars] using vars, named.trans frame.named,
       typed.trans frame.typed, out.trans frame.out, frame.strict, frame.ending,
       frame.unique, frame.quiet⟩) again
    obtain ⟨secondFalls, r, secondFrame, _⟩ := inner.scoped head second
    have secondFrame := secondFrame (secondFalls.trans (firstFalls.symm.trans active))
    obtain ⟨w, final, named', typed', out', pending'⟩ := loop_last (ps.reverse.map paramState) z r
    refine ⟨w, ⟨?_, named'.trans head.named, typed'.trans head.typed, out'.trans head.out,
      head.strict, head.ending, head.unique, head.quiet⟩, pending'.trans pending⟩
    simpa only [head.vars, secondFrame.vars, secondFrame.strict.1, ite_true] using final
  obtain ⟨w, endFrame, same⟩ := exit
  obtain ⟨ends, z, final, paths, steps⟩ := later endFrame rest
  rw [same] at paths steps
  refine ⟨by simpa [fallsBlock, falls] using ends, z, final, paths,
    InitializerRuns.cons (active := true) (fun _ => steps) ?_⟩
  intro n refs m env loc val calls input
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    apply Executes.nested 1
    have again := run.weaken (fun _ h => within.ready h)
    have pre : InitializerInput prog name ps false v.uninit env loc val m.store :=
      {input with empty := by simp}
    exact (execInitializerWhile cond again (n + 1) refs calls pre).weaken fun _ _ h => ⟨rfl, h⟩

end MojoGrimoire.Soundness
