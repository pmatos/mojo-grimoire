import MojoGrimoire.Soundness.InitializerFlow

/-!
Construction with nested branches, loops and calls. The first
write to an empty receiver may install a fieldwise construction. A scalar
write may use an initialized field of the receiver and may overwrite an
earlier write. The grammar imposes no initialization or exit test of its
own. Those facts come from the successful validation of the body.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Receiver and parameter writes, conditional blocks and loops. Both arms
inherit the input freshness. After a branch or in a loop a write cannot
rely on the receiver being entirely empty. -/
inductive InitializerWrites (prog : Program) (name : Name) (ps : List Param) : Bool → List Stmt → Prop where
  | nil {fresh} : InitializerWrites prog name ps fresh []
  | param {fresh p e body} (mem : p ∈ ps) (mutableParam : p.conv = .mutable)
      (sc : scalarParam p = true) (source : InitializerSource prog name ps fresh e p.ty)
      (tail : InitializerWrites prog name ps fresh body) :
      InitializerWrites prog name ps fresh (.assign (.var p.name) e :: body)
  | cons {fresh p e t body} (path : ReceiverField prog name p t)
      (source : InitializerSource prog name ps fresh e t)
      (tail : InitializerWrites prog name ps false body) :
      InitializerWrites prog name ps fresh (.assign p e :: body)
  | branch {fresh c yes no tail} (test : InitializerSource prog name ps fresh c .bool)
      (left : InitializerWrites prog name ps fresh yes) (right : InitializerWrites prog name ps fresh no)
      (rest : InitializerWrites prog name ps false tail) :
      InitializerWrites prog name ps fresh (.ifElse c yes no :: tail)
  | loop {fresh c body tail} (test : InitializerSource prog name ps false c .bool)
      (inner : InitializerWrites prog name ps false body) (rest : InitializerWrites prog name ps false tail) :
      InitializerWrites prog name ps fresh (.whileLoop c body :: tail)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {s last : Check.State} {receiver : VarState} {m : Machine} {rest : Env} {loc : Nat}
  {val : Value} {fd : FunDecl} {body : List Stmt}

theorem InitializerWrites.plain (writes : InitializerWrites prog name ps fresh body) :
    noValueReturn body = true ∧ QuietBlock body := by
  induction writes with
  | nil => exact ⟨by simp [noValueReturn], .nil⟩
  | cons _ _ _ ih | param _ _ _ _ _ ih => exact ⟨by simp [noValueReturn, ih.1], .assign ih.2⟩
  | branch _ _ _ _ l r tail =>
    exact ⟨by simp [noValueReturn, l.1, r.1, tail.1], .branch l.2 r.2 tail.2⟩
  | loop _ _ _ inner tail => exact ⟨by simp [noValueReturn, inner.1, tail.1], .loop tail.2⟩

/-- Each checked block runs from its entry state to its own outgoing
pending paths. Its receiver may still be incomplete. -/
theorem InitializerWrites.valid (writes : InitializerWrites prog name ps fresh body)
    (ok : checkProgram prog = .ok ()) : ValidInitializer prog fd name ps fresh body := by
  induction writes with
  | nil =>
    intro s last v frame block
    rw [Check.checkBlock_nil] at block
    cases block
    refine ⟨v, frame, fun p mem => ⟨p, mem, List.prefix_refl p⟩, ?_⟩
    intro fuel refs m rest loc val calls input
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact Executes.pure (input.post (.refl _ _))
  | @param fresh p e body mem mutableParam sc source tail ih =>
    intro s last v frame block
    obtain ⟨mid, step, later⟩ := Check.checkBlock_assignment block
    obtain ⟨mode, noList, wrong⟩ := source.mode (.var p.name)
    obtain ⟨checked, nextFrame⟩ := checkedInitializerParam frame.reset mem mutableParam
      mode noList wrong (source.checked ok frame.reset) step
    obtain ⟨w, final, paths, run⟩ := ih nextFrame later
    refine ⟨w, final, paths, ?_⟩
    intro fuel refs m rest loc val calls input
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have smaller := fun fragment => (calls fragment).mono (Nat.le_succ n)
      rw [execBlock]
      apply (writeInitializerParam input.cells frame.unique mem mutableParam sc
        ((checked rfl input).2 smaller) refs).bind
      rintro _ state ⟨rfl, grown⟩
      exact (run n refs smaller (input.overwrite grown)).weaken fun _ _ result =>
        (input.post grown).trans result
  | @cons fresh p e t body path source tail ih =>
    intro s last v frame block
    obtain ⟨mid, step, later⟩ := Check.checkBlock_assignment block
    have typed : typeOfPath prog v.ty p = some t := by rw [frame.typed]; exact path.typed
    obtain ⟨mode, noList, wrong⟩ := source.mode p
    obtain ⟨w, same, ty, out, pending, checked, update⟩ :=
      checkedInitializerAssign frame.reset.found frame.out path.steps path.field typed frame.reset.origins
        mode noList wrong (source.checked ok frame.reset) step
    obtain ⟨u, final, paths, run⟩ := ih (frame.reset.set same ty out update) later
    rw [frame.typed] at pending
    rw [pending] at paths run
    have within : PendingWithin v.uninit (initPart prog v.uninit (.struct name) (splitPlace p).2) :=
      fun _ mem => initPart_covered mem
    refine ⟨u, final, within.trans paths, run.prepend ?_⟩
    intro n refs m rest loc val calls input
    obtain ⟨prior, value⟩ := checked rfl input
    apply (writeReceiverField ok path input.slot input.ready prior input.away (value calls) refs).weaken
    rintro _ _ ⟨rfl, next, held, filled⟩
    exact ⟨rfl, next, filled, held⟩
  | branch test _ _ _ l r tail => exact .branch ok test l r tail
  | loop test inner _ bodyRun tail => exact .loop ok test inner.plain.2.2 bodyRun tail

/-- At the final exit, validation requires the receiver to be complete. -/
theorem InitializerWrites.run (writes : InitializerWrites prog name ps fresh body)
    (ok : checkProgram prog = .ok ()) (frame : ReceiverFrame name ps s receiver)
    (block : (checkBlock prog fd body).run s = .ok ((), last))
    (exit : last.live = true → ∃ after, (checkExit prog).run last = .ok ((), after))
    (cells : ParamCells prog ps m.store rest) (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (slot : m.store[loc]? = some val) (ready : ReceiverPathReady prog (.struct name) receiver.uninit val)
    (empty : fresh = true → val.empty = true) {fuel : Nat} (calls : OpFunctions prog → SafeCalls prog fuel) (refs : Bool) :
    Executes (execBlock prog fuel refs (receiverEnv name loc rest) body) m (fun env store =>
      env = receiverEnv name loc rest ∧ ∃ w, ReceiverPathReady prog (.struct name) [] w ∧
        Overwrites rest (m.store.setIfInBounds loc w) store) := by
  obtain ⟨w, final, _, run⟩ := writes.valid ok frame block
  obtain ⟨after, pass⟩ := exit final.strict.1
  have active := Check.initializerExitActive final.strict.1 final.strict.2
  have member : w ∈ last.vars := by simp [final.vars]
  have complete := (ReceiverPreservation.bindings_of_exit prog last active final.ending () after pass
    w member).1 (by rw [final.out]; rfl)
  rw [complete.1] at run
  exact run fuel refs calls ⟨cells, away, slot, ready, empty⟩

/-- The selected explicit initializer satisfies the body obligation of
`evalInitializer` at every fuel. No premise assumes the receiver is
initialized during validation or complete at exit. -/
theorem safeInitializerWrites {sd : StructDecl} {params : List Param} {fuel : Nat}
    (ok : checkProgram prog = .ok ()) (found : findStruct prog sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__") (each : ∀ p ∈ params, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (calls : OpFunctions prog → SafeCalls prog fuel)
    (writes : InitializerWrites prog sd.name params (!sd.fields.isEmpty) fd.body) :
    SafeInitializerBody prog sd fd fuel := by
  obtain ⟨unique, last, block, exit⟩ := accepted_initializer_block ok found init
  rw [signature, List.map_cons] at unique
  let v := paramState ⟨.out, "self", .struct sd.name⟩
  have frame : ReceiverFrame sd.name params (funStart prog fd .flow) v := by
    refine ⟨?_, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, unique, rfl⟩
    simp [funStart, bodyStates_initializer named, signature, v]
  intro n lt m rest loc blank cells away slot ready empty
  rw [signature, List.tail_cons] at cells
  rw [initReturns_of_noValueReturn fd writes.plain.1]
  let completed := fun store => ∃ w, ReceiverPathReady prog (.struct sd.name) [] w ∧
    Confined rest rest (m.store.setIfInBounds loc w) store ∧ Borrowed prog rest store
  refine (runBody_of_block (ret := fun _ _ => False) (done := completed)
    (post := InitializerPost prog sd.name [] rest loc m.store)
    n ?_ ?_).weaken ?_
  · intro k eq
    exact writes.run ok frame block (fun live => exit live writes.plain.2.outside)
      cells away slot ready (fun fresh => empty.trans fresh) (fun fragment => (calls fragment).mono (show k ≤ fuel by omega)) _
  · rintro k _ state _ ⟨rfl, w, done, held⟩
    rw [destroyOwned_receiver]
    have after := (cells.setReceiver away w).overwrite held
    have ordinary := ParamCells.frame (fd := {fd with params}) .flow after each
      (List.nodup_cons.mp unique).2 noDeinit
    apply (destroyOwnedScalar ordinary k).weaken
    rintro _ store ⟨clean, confined⟩
    exact ⟨w, done, (Confined.ofOverwrites held).trans confined, clean.borrowed⟩
  · rintro _ _ (⟨_, done⟩ | impossible)
    · exact done
    · exact impossible.elim

/-- For a source program, validation supplies call safety exactly in
the case where the body uses the ordinary scalar fragment. -/
theorem safeSourceInitializerWrites (program : SourceProgram) {sd : StructDecl} {params : List Param}
    (ok : checkProgram program.core = .ok ()) (found : findStruct program.core sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__")
    (each : ∀ p ∈ params, scalarParam p = true ∨ structParam program.core p = true)
    (noDeinit : NoDeinit program.core)
    (writes : InitializerWrites program.core sd.name params (!sd.fields.isEmpty) fd.body) (fuel : Nat) :
    SafeInitializerBody program.core sd fd fuel :=
  safeInitializerWrites ok found init signature named each noDeinit
    (fun fragment => opSafeCalls program fragment ok fuel) writes

/-- Using the validated body at a construction site discharges the
initializer premise at both reads of the completed receiver. -/
theorem evalInitializerWrites {sd : StructDecl} {params : List Param} {vars : List VarState}
    {env : Env} {args : List Expr} {n : Nat}
    (ok : checkProgram prog = .ok ()) (found : findStruct prog sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__") (each : ∀ p ∈ params, scalarParam p = true ∨ structParam prog p = true)
    (writes : InitializerWrites prog sd.name params (!sd.fields.isEmpty) fd.body)
    (argsRun : ArgsRun prog vars env {fd with params} args)
    (calls : SafeCalls prog n) (frame : ScalarFrame prog m.store vars env) :
    Executes (evalCall prog (n + 1) env (.call sd.name args) [] [] [] false) m
      (fun r store => (∃ w, r = .value w ∧ WholeValue prog (.struct sd.name) w) ∧
        Overwrites env m.store store) :=
  evalInitializer ok found init signature each argsRun calls
    (safeInitializerWrites ok found init signature named each frame.noDeinit (fun _ => calls) writes) frame

end MojoGrimoire.Soundness
