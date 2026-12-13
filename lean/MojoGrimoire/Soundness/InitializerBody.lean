import MojoGrimoire.Soundness.InitializerRecursion

/-!
Construction with nested branches, loops, calls and early returns. The first
write to an empty receiver may install a fieldwise construction. A scalar
write may use an initialized field of the receiver and may overwrite an
earlier write. The grammar imposes no initialization or exit test of its
own. Those facts come from the successful validation of the body.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Receiver and parameter writes, conditional blocks and loops. Both arms
inherit the input freshness. After a branch or in a loop a write cannot
rely on the receiver being entirely empty. Unreachable suffixes use the
same grammar as other blocks. A value return can supply a copy
or call the same initializer recursively with scalar expressions and
forwarded borrows. -/
inductive InitializerWrites (prog : Program) (name : Name) (ps : List Param) : Bool → List Stmt → Prop where
  | nil {fresh} : InitializerWrites prog name ps fresh []
  | ret {fresh tail} (rest : InitializerWrites prog name ps fresh tail) :
      InitializerWrites prog name ps fresh (.ret none :: tail)
  | copy {fresh x tail} (source : x = "self" ∨ ⟨.read, x, .struct name⟩ ∈ ps)
      (rest : InitializerWrites prog name ps fresh tail) :
      InitializerWrites prog name ps fresh (.ret (some (.copy (.var x))) :: tail)
  | recur {fresh args tail} (fragment : OpFunctions prog)
      (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
      (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
      (forwards : initializerForward prog name ps args ps = true)
      (fields : ∀ a prm, (a, prm) ∈ args.zip ps → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g))
      (rest : InitializerWrites prog name ps fresh tail) :
      InitializerWrites prog name ps fresh (.ret (some (.call name args)) :: tail)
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

theorem InitializerWrites.quiet (writes : InitializerWrites prog name ps fresh body) :
    QuietBlock body := by
  induction writes with
  | nil => exact .nil
  | ret _ ih | copy _ _ ih | recur _ _ _ _ _ _ ih => exact .ret _ ih
  | cons _ _ _ ih | param _ _ _ _ _ ih => exact .assign ih
  | branch _ _ _ _ l r tail => exact .branch l r tail
  | loop _ _ _ _ tail => exact .loop tail

/-- No frame is required for a block after a return. Its validation
can record writes, but it cannot revive a path at a later join. -/
theorem InitializerWrites.staysDead (writes : InitializerWrites prog name ps fresh body) :
    StaysDead prog fd body := by
  induction writes with
  | nil => exact .nil
  | ret _ ih | copy _ _ ih | recur _ _ _ _ _ _ ih => exact .ret _ ih
  | param _ _ _ source _ ih => exact .assign rfl rfl source.plain ih
  | cons path source _ ih =>
    exact .assign (splitPlace_fields path.steps).2
      (Untouched.placeRoot_plain _ _ (placeRoot_of_fieldSteps path.steps)) source.plain ih
  | branch test _ _ _ l r tail => exact .branch test.plain l r tail
  | loop test inner _ _ tail => exact .loop test.plain inner.quiet.2 tail

/-- At every reachable exit the receiver has no pending paths. -/
theorem ReceiverFrame.complete (frame : ReceiverFrame name ps s receiver)
    (exit : ∃ after, (checkExit prog).run s = .ok ((), after)) : receiver.uninit = [] := by
  obtain ⟨after, pass⟩ := exit
  have active := Check.initializerExitActive frame.strict.1 frame.strict.2
  have member : receiver ∈ s.vars := by simp [frame.vars]
  exact ((ReceiverPreservation.bindings_of_exit prog s active frame.ending () after pass
    receiver member).1 (by rw [frame.out]; rfl)).1

/-- Each checked block runs from its entry state to its own outgoing
pending paths. Its receiver may still be incomplete. -/
theorem InitializerWrites.valid (writes : InitializerWrites prog name ps fresh body)
    {sd : StructDecl} (ok : checkProgram prog = .ok ())
    (found : findStruct prog name = some sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none)
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) : ValidInitializer prog fd name ps fresh body := by
  induction writes with
  | nil =>
    intro s last v frame linked block
    rw [Check.checkBlock_nil] at block
    cases block
    refine ⟨frame.strict.1, v, fun _ => frame, linked, fun p mem => ⟨p, mem, List.prefix_refl p⟩, ?_⟩
    simp only [initBody]
    intro fuel refs m rest loc val calls input safe
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact Executes.pure ⟨frame.strict.1, input.preserve safe (.refl _ _)⟩
  | ret tail _ =>
    intro s last v frame linked block
    obtain ⟨mid, step, rest⟩ := Check.checkBlock_step block
    obtain ⟨left, exit⟩ := Check.checkStmt_bareReturn step
    have dead := tail.staysDead left rest
    have complete := frame.reset.complete exit
    refine ⟨dead, v, fun h => (by cases dead.symm.trans h), linked, fun p mem => ⟨p, mem, List.prefix_refl p⟩, ?_⟩
    simp only [initBody]
    refine InitializerRuns.cons (active := false) (w := v) (fun h => by cases h) ?_
    intro fuel refs m rest loc val calls input safe
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [execStmt]
      apply Executes.nested 1
      simp only [pure_bind]
      rw [complete] at input
      apply (InitializerPost.cleanup (m := m) fd n each noDeinit frame.unique
        input.cells input.away (input.post (.refl _ _))).noReturn.bind
      exact fun _ _ done => Executes.returned done
  | @copy fresh x _ source tail _ =>
    apply ValidInitializer.replace tail.staysDead signature result origin each noDeinit (copyVar_mode prog x) rfl rfl
    intro s v frame
    exact (frame.copyReplacement (fresh := fresh) ok source).weaken fun _ value _ => value
  | @recur fresh args _ fragment ordinary allArgs forwards fields tail _ =>
    apply ValidInitializer.replace tail.staysDead signature result origin each noDeinit
      (by rw [Check.checkExpr_asValue, Check.checkExprAs_call, Check.checkExprAs_call]) rfl rfl
    intro s v frame
    exact (frame.recursiveReplacement (fresh := fresh) ok found init signature fragment ordinary allArgs forwards fields).weaken
      fun _ value _ => value
  | @param fresh p e body mem mutableParam sc source tail ih =>
    intro s last v frame linked block
    obtain ⟨mid, step, later⟩ := Check.checkBlock_assignment block
    obtain ⟨mode, noList, wrong⟩ := source.mode (.var p.name)
    obtain ⟨checked, nextFrame⟩ := checkedInitializerParam frame.reset mem mutableParam
      mode noList wrong (source.checked ok frame.reset) step
    obtain ⟨ends, w, final, endLinked, paths, run⟩ := ih nextFrame linked later
    simp only [initBody]
    refine ⟨by simpa [fallsBlock, falls] using ends, w, final, endLinked, paths, ?_⟩
    intro fuel refs m rest loc val calls input safe
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have smaller := calls.mono (Nat.le_succ n)
      rw [execBlock]
      apply (writeInitializerParam input.cells frame.unique mem mutableParam sc
        ((checked rfl input).2 smaller.ordinary) refs).noReturn.bind
      rintro _ state ⟨rfl, grown⟩
      have prior := input.post grown
      exact (run n refs smaller (input.overwrite grown) safe).mono
        (fun _ _ result => ⟨result.1, prior.trans result.2.1, result.2.2⟩) (fun _ _ => prior.exit)
  | @cons fresh p e t body path source tail ih =>
    intro s last v frame linked block
    obtain ⟨mid, step, later⟩ := Check.checkBlock_assignment block
    have typed : typeOfPath prog v.ty p = some t := by rw [frame.typed]; exact path.typed
    obtain ⟨mode, noList, wrong⟩ := source.mode p
    obtain ⟨checked, update⟩ :=
      checkedInitializerAssign frame.reset.found frame.out path.steps path.field typed frame.reset.origins
        mode noList wrong (source.checked ok frame.reset) step
    let w := receiverAssigned prog v (splitPlace p).2
    have assigned : PartsLinked prog 0 w :=
      assigned_linked ok linked (by rw [frame.typed]; exact path.declared.declaredNames)
    obtain ⟨ends, u, final, endLinked, paths, run⟩ :=
      ih (frame.reset.set (w := w) rfl rfl rfl update) assigned later
    have within : PendingWithin v.uninit w.uninit := fun _ mem => initPart_covered mem
    simp only [initBody]
    refine ⟨by simpa [fallsBlock, falls] using ends, u, final, endLinked, within.trans paths,
      InitializerRuns.cons (active := true) (fun _ => run) ?_⟩
    intro n refs m rest loc val calls input safe
    obtain ⟨prior, value⟩ := checked rfl input
    apply (writeReceiverField ok path input.slot input.ready prior input.away (value calls.ordinary) refs).noReturn.weaken
    rintro _ _ ⟨rfl, next, held, filled⟩
    have pending : w.uninit = initPart prog v.uninit (.struct name) (splitPlace p).2 :=
      congrArg (fun t => initPart prog v.uninit t (splitPlace p).2) frame.typed
    rw [← pending] at filled
    refine ⟨rfl, ⟨rfl, next, filled, held⟩, ?_⟩
    intro x slot permit
    have lt := (getElem?_eq_some_iff.mp input.slot).choose
    have same := (held.outside (by simpa using lt) input.away).trans
      (Array.getElem?_setIfInBounds_self_of_lt lt)
    cases Option.some.inj (slot.symm.trans same)
    have complete : w.uninit = [] := assigned_complete linked permit
    rw [complete] at filled
    exact .inr (filled.whole ok)
  | branch test _ _ rest l r tail => exact .branch ok test l r tail rest.staysDead
  | loop test inner _ bodyRun tail => exact .loop ok test inner.quiet.2 bodyRun tail

/-- At the final exit, validation requires the receiver to be complete. -/
theorem InitializerWrites.run (writes : InitializerWrites prog name ps fresh body)
    {sd : StructDecl} (ok : checkProgram prog = .ok ())
    (found : findStruct prog name = some sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none)
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (frame : ReceiverFrame name ps s receiver)
    (linked : PartsLinked prog 0 receiver) (safe : ReceiverSafe prog name receiver val)
    (block : (checkBlock prog fd body).run s = .ok ((), last))
    (exit : last.live = true → ∃ after, (checkExit prog).run last = .ok ((), after))
    (input : InitializerInput prog name ps fresh receiver.uninit rest loc val m.store)
    {fuel : Nat} (calls : InitializerCalls prog name fuel) (refs : Bool) :
    Executes (execBlock prog fuel refs (receiverEnv name loc rest) (initBody [] body)) m
      (InitializerPost prog name [] rest loc m.store) (fun _ => InitializerExit prog name rest loc m.store) := by
  obtain ⟨_, w, final, _, _, run⟩ := writes.valid ok found init signature result origin each noDeinit frame linked block
  apply (run fuel refs calls input safe).weaken
  rintro env store ⟨live, done, _⟩
  rw [(final live).complete (exit live)] at done
  exact done

/-- The selected explicit initializer satisfies the body obligation of
`evalInitializer` with call safety one fuel level below the bound.
The proof derives completeness from validation at each exit. -/
theorem safeInitializerWrites {sd : StructDecl} {params : List Param} {fuel : Nat}
    (ok : checkProgram prog = .ok ()) (found : findStruct prog sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__") (each : ∀ p ∈ params, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (calls : OpFunctions prog → SafeCalls prog (fuel - 1))
    (writes : InitializerWrites prog sd.name params (!sd.fields.isEmpty) fd.body) :
    SafeInitializerBody prog sd fd fuel := by
  obtain ⟨unique, result, origin, last, block, exit⟩ := accepted_initializer_block ok found init
  rw [signature, List.map_cons] at unique
  let v := initSelfState ⟨.out, "self", .struct sd.name⟩ sd.fields.isEmpty
  have frame : ReceiverFrame sd.name params (funStart prog fd .flow) v := by
    refine ⟨?_, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, unique, rfl⟩
    exact bodyStates_initializer found named signature (List.nodup_cons.mp unique).1
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro n lt m rest loc blank cells away slot ready empty
    rw [signature, List.tail_cons] at cells
    have linked : PartsLinked prog 0 v := by
      unfold v initSelfState
      cases sd.fields.isEmpty
      · exact PartsLinked.blank prog 0 "self" (.struct sd.name) .constructing
      · exact PartsLinked.whole prog 0 "self" (.struct sd.name) .constructing
    have paths : ReceiverPathReady prog (.struct sd.name) v.uninit blank := by
      cases full : sd.fields.isEmpty with
      | false => simpa [v, initSelfState, full] using ready
      | true =>
        have whole := (initialReceiver found ready empty).resolve_left (by simp [empty, full])
        refine ⟨ready.typed, ?_⟩
        intro q _ _ missing
        exact absurd missing (initializedPath_not_blank blank q whole.1.initialized)
    have safe : ReceiverSafe prog sd.name v blank :=
      fun _ => (initialReceiver found ready empty).imp_right And.left
    simp only [initReturns]
    let completed := InitializerExit prog sd.name rest loc m.store
    refine (runBody_of_block (ret := fun _ => completed) (done := completed)
      (post := InitializerPost prog sd.name [] rest loc m.store) n ?_ ?_).weaken ?_
    · intro k eq
      have lt : k < fuel := by omega
      have ordinary : OpFunctions prog → SafeCalls prog k := fun fragment => (calls fragment).mono (by omega)
      have smaller : InitializerCalls prog sd.name k := by
        refine ⟨ordinary, ?_⟩
        intro decl ctor selected chosen
        cases Option.some.inj (selected.symm.trans found)
        cases Option.some.inj (chosen.symm.trans init)
        exact ih k lt (fun fragment => (ordinary fragment).mono (Nat.sub_le _ _))
      exact writes.run ok found init signature result origin each noDeinit frame linked safe block
        (fun live => exit live writes.quiet.1) ⟨cells, away, slot, paths, fun fresh => empty.trans fresh⟩ smaller _
    · intro k env state _ done
      exact done.cleanup fd k each noDeinit unique cells away
    · rintro _ _ (⟨_, done⟩ | done) <;> exact done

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
    (safeInitializerWrites ok found init signature named each frame.noDeinit
      (fun _ => calls.mono (Nat.sub_le _ _)) writes) frame

end MojoGrimoire.Soundness
