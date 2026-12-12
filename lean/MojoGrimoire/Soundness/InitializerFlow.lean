import MojoGrimoire.Check.EndBranches
import MojoGrimoire.Soundness.InitializerRun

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

/-- A checked initializer block keeps its receiver frame if it falls
through. A return must instead supply a complete receiver. -/
def ValidInitializer (prog : Program) (fd : FunDecl) (name : Name) (ps : List Param)
    (fresh : Bool) (body : List Stmt) : Prop :=
  ∀ ⦃s last : Check.State⦄ ⦃v : VarState⦄, ReceiverFrame name ps s v → PartsLinked prog 0 v →
    (checkBlock prog fd body).run s = .ok ((), last) →
    last.live = fallsBlock body ∧ ∃ w, (last.live = true → ReceiverFrame name ps last w) ∧
      PartsLinked prog 0 w ∧ PendingWithin v.uninit w.uninit ∧
      InitializerRuns prog name ps fresh v w last.live (initBody [] body)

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
    last.live = fallsBlock body ∧ ∃ w, (last.live = true → ReceiverFrame name ps last w) ∧
      PartsLinked prog 0 w ∧ PendingWithin v.uninit w.uninit ∧
      InitializerRuns prog name ps fresh v w last.live (initBody [] body) := by
  obtain ⟨mid, ran, live, same⟩ := checkScope_block scope
  obtain ⟨falls, w, out, changes⟩ := valid frame linked ran
  rw [live]
  refine ⟨falls, w, ?_, changes⟩
  intro active
  have final := out active
  rw [same (by simp [frame.vars, final.vars])]
  exact final

/-- A reachable arm preserves the receiver. An impossible arm remains
dead even when its ordinary names and types are valid. -/
theorem ValidInitializer.arm (valid : ValidInitializer prog fd name ps fresh body)
    (dead : StaysDead prog fd body) (frame : ReceiverFrame name ps s v)
    (linked : PartsLinked prog 0 v) {b : Bool}
    (scope : (checkScope prog fd body).run (s.taking c b) = .ok ((), last)) :
    last.live = (canTake c b && fallsBlock body) ∧ ∃ w, (last.live = true → ReceiverFrame name ps last w) ∧
      PartsLinked prog 0 w ∧ PendingWithin v.uninit w.uninit ∧
      (canTake c b = true → InitializerRuns prog name ps fresh v w last.live (initBody [] body)) := by
  cases take : canTake c b with
  | false =>
    have off := dead.scoped (by simp [State.taking, take]) scope
    exact ⟨off, v, fun h => (by cases off.symm.trans h), linked, fun p h => ⟨p, h, List.prefix_refl _⟩,
      fun h => by contradiction⟩
  | true =>
    have start : s.taking c b = s := by simp [State.taking, take]
    rw [start] at scope
    obtain ⟨reach, w, out, link, within, runs⟩ := valid.scoped frame linked scope
    exact ⟨reach, w, out, link, within, fun _ => runs⟩

/-- Only arms reaching the join must leave the receiver ready there. -/
theorem ValidInitializer.branch (ok : checkProgram prog = .ok ())
    (condition : InitializerSource prog name ps fresh c .bool)
    (left : ValidInitializer prog fd name ps fresh yes) (right : ValidInitializer prog fd name ps fresh no)
    (deadYes : StaysDead prog fd yes) (deadNo : StaysDead prog fd no)
    (later : ValidInitializer prog fd name ps false tail)
    (unreachable : StaysDead prog fd tail) :
    ValidInitializer prog fd name ps fresh (.ifElse c yes no :: tail) := by
  intro s last v frame linked block
  obtain ⟨mid, step, rest⟩ := checkBlock_step block
  obtain ⟨t, a, b, test, y, n, rfl⟩ := checkStmt_if step
  obtain ⟨start, cond⟩ := condition.condition ok frame.reset test
  obtain ⟨fallYes, l, yesFrame, yesLinked, yesPaths, yesRun⟩ := left.arm deadYes start linked y
  obtain ⟨fallNo, r, noFrame, noLinked, noPaths, noRun⟩ := right.arm deadNo
    (s := {t with events := a.events, breaks := a.breaks, continues := a.continues}) (v := v) (by exact ⟨start.vars, start.named, start.typed, start.out, start.strict,
      start.ending, start.unique, start.quiet⟩) linked (c := c) (b := false) n
  have joined : ∃ z, ((a.live || b.live) = true → ReceiverFrame name ps (joinStates a b) z) ∧
      PartsLinked prog 0 z ∧ PendingWithin v.uninit z.uninit ∧
      (canTake c true = true → InitializerRuns prog name ps fresh v z (a.live || b.live) (initBody [] yes)) ∧
      (canTake c false = true → InitializerRuns prog name ps fresh v z (a.live || b.live) (initBody [] no)) := by
    cases ha : a.live with
    | false =>
      rw [joinStates_deadLeft ha, Bool.false_or]
      rw [ha] at yesRun
      exact ⟨r, noFrame, noLinked, noPaths, fun h => (yesRun h).dead, noRun⟩
    | true =>
      rw [ha] at yesRun
      cases hb : b.live with
      | false =>
        rw [joinStates_deadRight ha hb, Bool.true_or]
        rw [hb] at noRun
        exact ⟨l, fun _ => yesFrame ha, yesLinked, yesPaths, yesRun, fun h => (noRun h).dead⟩
      | true =>
        rw [joinStates_live ha hb, Bool.true_or]
        rw [hb] at noRun
        have leftFrame := yesFrame ha
        have rightFrame := noFrame hb
        have ty := rightFrame.typed.trans leftFrame.typed.symm
        refine ⟨_, ?_, yesLinked.join noLinked ty,
          fun p mem => (mem_joinUninit mem).elim (yesPaths p) (noPaths p),
          fun h => (yesRun h).weaken (fun _ => PendingWithin.ready (fun _ mem => joinUninit_covers_left mem))
            (mayEnd_join_left (w := r) yesLinked),
          fun h => (noRun h).weaken (fun _ => PendingWithin.ready (fun _ mem => joinUninit_covers_right mem))
            (mayEnd_join_right noLinked ty)⟩
        intro _
        refine ⟨?_, leftFrame.named, leftFrame.typed, leftFrame.out, leftFrame.strict,
          leftFrame.ending, frame.unique, leftFrame.quiet⟩
        simpa only [leftFrame.vars, rightFrame.vars] using branch_last (ps.reverse.map paramState) l r
  obtain ⟨z, atJoin, joinLinked, within, leftRun, rightRun⟩ := joined
  simp only [fallsBlock, falls, ← fallYes, ← fallNo, initBody]
  cases active : (a.live || b.live) with
  | false =>
    obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp active
    rw [joinStates_deadLeft ha] at rest
    have dead := unreachable (by exact hb) rest
    rw [active] at leftRun rightRun
    exact ⟨dead, z, fun h => (by cases dead.symm.trans h), joinLinked, within,
      InitializerRuns.cons (active := false) (w := z)
        (fun h => by cases h) (execInitializerIf cond leftRun rightRun)⟩
  | true =>
    have ready := atJoin active
    obtain ⟨ends, u, final, finalLinked, paths, run⟩ := later (v := z)
      (by exact ⟨ready.vars, ready.named, ready.typed, ready.out, ready.strict,
        ready.ending, ready.unique, ready.quiet⟩) joinLinked rest
    rw [active] at leftRun rightRun
    exact ⟨ends, u, final, finalLinked, within.trans paths,
      InitializerRuns.cons (active := true) (fun _ => run) (execInitializerIf cond leftRun rightRun)⟩

/-- Each iteration runs from the first joined head. If its lifetime
may end, the first pass already preserves that fact. Otherwise the
second pass has the right input and needs no lifetime fact on output. -/
theorem ValidInitializer.loop (ok : checkProgram prog = .ok ())
    (condition : InitializerSource prog name ps false c .bool)
    (free : blockOwnExits body = false) (inner : ValidInitializer prog fd name ps false body)
    (deadBody : StaysDead prog fd body) (later : ValidInitializer prog fd name ps false tail)
    (deadTail : StaysDead prog fd tail) :
    ValidInitializer prog fd name ps fresh (.whileLoop c body :: tail) := by
  intro s last v frame linked block
  obtain ⟨mid, step, rest⟩ := checkBlock_step block
  obtain ⟨t, a, test, first, endState⟩ := checkStmt_while free step
  obtain ⟨start, cond⟩ := condition.condition ok frame.reset test
  obtain ⟨firstFalls, l, firstFrame, firstLinked, within, run⟩ := inner.arm deadBody start linked first
  have exit : ∃ w z, mid.live = canTake c false ∧ (mid.live = true → ReceiverFrame name ps mid w) ∧
      PartsLinked prog 0 w ∧
      w.uninit = z.uninit ∧ z.uninit = v.uninit ∧
      (ReceiverMayEnd prog w → ReceiverMayEnd prog z) ∧
      (ReceiverMayEnd prog z → ReceiverMayEnd prog v) ∧
      (canTake c true = true → InitializerRuns prog name ps false z z a.live (initBody [] body)) := by
    rcases endState with ⟨rfl, stable⟩ | ⟨active, u, b, again, second, rfl⟩
    · refine ⟨v, v, by simp [State.taking, start.strict.1],
        fun h => ⟨start.vars, start.named, start.typed, start.out, ⟨h, start.strict.2⟩,
          start.ending, start.unique, start.quiet⟩, linked, rfl, rfl, id, id, ?_⟩
      intro take
      specialize run take
      cases active : a.live with
      | false => rw [active] at run; exact run.dead
      | true =>
        have back := firstFrame active
        have same : joinMay v l = v := loop_stable (vs := ps.reverse.map paramState)
          (by simpa only [frame.vars, back.vars] using stable active)
        rw [active] at run
        exact run.weaken (fun _ => within.ready) fun permitted =>
          mayEnd_loop_right firstLinked (back.typed.trans frame.typed.symm) within
            (show ReceiverMayEnd prog (joinMay v l) by rw [same]; exact permitted)
    have back := firstFrame active
    have ty := back.typed.trans frame.typed.symm
    have joined := linked.joinMay firstLinked ty
    obtain ⟨head, _⟩ := condition.condition ok (receiver := joinMay v l)
      (by exact ⟨by simpa only [frame.vars, back.vars] using loop_last (ps.reverse.map paramState) v l,
        frame.named, frame.typed, frame.out, frame.strict, frame.ending, frame.unique, frame.quiet⟩) again
    obtain ⟨secondFalls, r, secondFrame, secondLinked, cover, rerun⟩ := inner.scoped head joined second
    have reaches := Bool.and_eq_true_iff.mp (firstFalls.symm.trans active)
    have secondFrame := secondFrame (secondFalls.trans reaches.2)
    have secondTy := secondFrame.typed.trans head.typed.symm
    refine ⟨joinMay (joinMay v l) r, joinMay v l,
      by simp [State.taking, head.strict.1],
      fun h => ⟨?_, head.named, head.typed, head.out, ⟨h, head.strict.2⟩, head.ending, head.unique, head.quiet⟩,
      joined.joinMay secondLinked secondTy, rfl, rfl, mayEnd_loop_left (w := r) joined,
      mayEnd_loop_left (w := l) linked, ?_⟩
    · simpa only [head.vars, secondFrame.vars, secondFrame.strict.1, ite_true] using
        loop_last (ps.reverse.map paramState) (joinMay v l) r
    intro take
    specialize run take
    by_cases permit : ReceiverMayEnd prog (joinMay v l)
    · exact (run.start (z := joinMay v l) rfl (fun _ => permit)).weaken (fun _ => within.ready)
        (mayEnd_loop_right firstLinked ty within)
    · rw [firstFalls, take, Bool.true_and, ← secondFalls]
      exact rerun.weaken (fun _ => cover.ready) (fun h => (permit h).elim)
  obtain ⟨w, z, endLive, endFrame, endLinked, wz, zv, endHead, headEntry, again⟩ := exit
  have tailRun : last.live = (canTake c false && fallsBlock tail) ∧ ∃ u,
      (last.live = true → ReceiverFrame name ps last u) ∧ PartsLinked prog 0 u ∧ PendingWithin v.uninit u.uninit ∧
      (canTake c false = true → InitializerRuns prog name ps false w u last.live (initBody [] tail)) := by
    cases out : canTake c false with
    | false =>
      have off := deadTail (endLive.trans out) rest
      exact ⟨off, v, fun h => (by cases off.symm.trans h), linked, fun p h => ⟨p, h, List.prefix_refl _⟩,
        fun h => by contradiction⟩
    | true =>
      obtain ⟨ends, u, final, finalLinked, paths, steps⟩ :=
        later (endFrame (endLive.trans out)) endLinked rest
      rw [wz, zv] at paths
      exact ⟨ends, u, final, finalLinked, paths, fun _ => steps⟩
  obtain ⟨ends, u, final, finalLinked, paths, steps⟩ := tailRun
  simp only [initBody]
  refine ⟨ends, u, final, finalLinked, paths, InitializerRuns.cons steps ?_⟩
  intro n refs m env loc val calls input prior
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    apply Executes.nested 1
    have pre : InitializerInput prog name ps false z.uninit env loc val m.store := by
      rw [zv]
      exact {input with empty := by simp}
    rw [← zv] at cond
    apply (execInitializerWhile cond again (n + 1) refs calls pre (fun h => prior (headEntry h))).weaken
    rintro _ _ ⟨take, post, safe⟩
    exact ⟨take, wz.symm ▸ post, fun x slot h => safe x slot (endHead h)⟩

end MojoGrimoire.Soundness
