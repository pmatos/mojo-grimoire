import MojoGrimoire.Soundness.InitializerRun

/-!
The exit of each initializer block determines which field paths may still
be blank. Branches combine both sets of pending paths. Writes only remove
or split pending paths, so the first pass through a loop suffices to prove
the invariant for every iteration, even if a second pass updates the
other parts of the validation state.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Each outgoing marker was covered at entry. -/
def PendingWithin (before after : List Path) : Prop :=
  ∀ p ∈ after, ∃ q ∈ before, q <+: p

/-- A checked initializer block keeps the receiver frame and runs at
the outgoing pending paths. -/
def ValidInitializer (prog : Program) (fd : FunDecl) (name : Name) (ps : List Param)
    (fresh : Bool) (body : List Stmt) : Prop :=
  ∀ ⦃s last : Check.State⦄ ⦃v : VarState⦄, ReceiverFrame name ps s v →
    (checkBlock prog fd body).run s = .ok ((), last) →
    ∃ w, ReceiverFrame name ps last w ∧ PendingWithin v.uninit w.uninit ∧
      InitializerRuns prog name ps fresh v.uninit w.uninit body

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
    ∃ w, ReceiverFrame name ps last w ∧ PendingWithin v.uninit w.uninit ∧
      InitializerRuns prog name ps fresh v.uninit w.uninit body := by
  obtain ⟨mid, ran, same⟩ := checkScope_block scope
  obtain ⟨w, out, changes⟩ := valid frame ran
  rw [same (by simp [frame.vars, out.vars])]
  exact ⟨w, out, changes⟩

/-- The selected arm leaves a receiver ready at the join. -/
theorem ValidInitializer.branch (ok : checkProgram prog = .ok ())
    (condition : InitializerSource prog name ps fresh c .bool)
    (left : ValidInitializer prog fd name ps fresh yes) (right : ValidInitializer prog fd name ps fresh no)
    (later : ValidInitializer prog fd name ps false tail) :
    ValidInitializer prog fd name ps fresh (.ifElse c yes no :: tail) := by
  intro s last v frame block
  obtain ⟨mid, step, rest⟩ := checkBlock_step block
  obtain ⟨t, a, b, test, y, n, rfl⟩ := checkStmt_if step
  obtain ⟨start, cond⟩ := condition.condition ok frame.reset test
  obtain ⟨l, yesFrame, yesPaths, yesRun⟩ := left.scoped start y
  obtain ⟨r, noFrame, noPaths, noRun⟩ := right.scoped
    (v := v) (by exact ⟨start.vars, start.named, start.typed, start.out, start.strict,
      start.ending, start.unique, start.quiet⟩) n
  rw [joinStates_live yesFrame.strict.1 noFrame.strict.1] at rest
  obtain ⟨z, vars, named, typed, out, pending⟩ := branch_last (ps.reverse.map paramState) l r
  obtain ⟨u, final, paths, run⟩ := later (v := z)
    (by exact ⟨by simpa only [yesFrame.vars, noFrame.vars] using vars, named.trans yesFrame.named,
      typed.trans yesFrame.typed, out.trans yesFrame.out, yesFrame.strict, yesFrame.ending,
      frame.unique, yesFrame.quiet⟩) rest
  have within : PendingWithin v.uninit z.uninit := by
    intro p mem
    rw [pending] at mem
    exact (mem_joinUninit mem).elim (yesPaths p) (noPaths p)
  refine ⟨u, final, within.trans paths, run.prepend ?_⟩
  rw [pending]
  exact execInitializerIf cond (yesRun.weaken fun _ => PendingWithin.ready
    (fun _ mem => joinUninit_covers_left mem)) (noRun.weaken fun _ => PendingWithin.ready
      (fun _ mem => joinUninit_covers_right mem))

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
  obtain ⟨l, firstFrame, within, run⟩ := inner.scoped start first
  have exit : ∃ w, ReceiverFrame name ps mid w ∧ w.uninit = v.uninit := by
    rcases endState with rfl | ⟨u, b, again, second, rfl⟩
    · exact ⟨v, ⟨start.vars, start.named, start.typed, start.out, start.strict,
        start.ending, start.unique, start.quiet⟩, rfl⟩
    obtain ⟨z, vars, named, typed, out, pending⟩ := loop_last (ps.reverse.map paramState) v l
    obtain ⟨head, _⟩ := condition.condition ok (receiver := z)
      (by exact ⟨by simpa only [frame.vars, firstFrame.vars] using vars, named.trans frame.named,
       typed.trans frame.typed, out.trans frame.out, frame.strict, frame.ending,
       frame.unique, frame.quiet⟩) again
    obtain ⟨r, secondFrame, _⟩ := inner.scoped head second
    obtain ⟨w, final, named', typed', out', pending'⟩ := loop_last (ps.reverse.map paramState) z r
    refine ⟨w, ⟨?_, named'.trans head.named, typed'.trans head.typed, out'.trans head.out,
      head.strict, head.ending, head.unique, head.quiet⟩, pending'.trans pending⟩
    simpa only [head.vars, secondFrame.vars, secondFrame.strict.1, ite_true] using final
  obtain ⟨w, endFrame, same⟩ := exit
  obtain ⟨z, final, paths, steps⟩ := later endFrame rest
  rw [same] at paths steps
  refine ⟨z, final, paths, steps.prepend ?_⟩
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
    exact execInitializerWhile cond again (n + 1) refs calls pre

end MojoGrimoire.Soundness
