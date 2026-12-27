import MojoGrimoireProofs.Soundness.InitializerRecursion
import MojoGrimoireProofs.Soundness.InitializerFilled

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
  | recur {fresh args tail}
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
  | ret _ ih | copy _ _ ih | recur _ _ _ _ _ ih => exact .ret _ ih
  | cons _ _ _ ih | param _ _ _ _ _ ih => exact .assign ih
  | branch _ _ _ _ l r tail => exact .branch l r tail
  | loop _ _ _ _ tail => exact .loop tail

/-- Naming the target of the value changes nothing for a copy or a call. -/
theorem copyVar_mode (prog : Program) (x : Name) (p : Place) :
    checkExprAs prog false (.copy (.var x)) false (some p) = checkExpr prog (.copy (.var x)) := by
  change _ = checkExprAs prog false (.copy (.var x))
  rw [checkExprAs, checkExprAs]

/-- Each checked block runs from its entry state to its own outgoing
pending paths. Its receiver may still be incomplete. -/
theorem InitializerWrites.valid (writes : InitializerWrites prog name ps fresh body)
    {sd : StructDecl} (setting : InitializerSetting prog ps) (callee : OrdinaryCallee name)
    (found : Check.Declares prog name sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none) : ValidInitializer prog fd name ps fresh body := by
  have ok := setting.ok
  induction writes with
  | nil =>
    intro s last v frame linked block
    rw [Check.checkBlock_nil] at block
    cases block
    refine ⟨by simp [fallsBlock], v, frame, linked, fun p mem => ⟨p, mem, List.prefix_refl p⟩, fun live => ?_⟩
    simp only [initBody]
    intro fuel refs m rest loc val calls input safe
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact Executes.pure ⟨live, input.preserve safe (.refl _ _)⟩
  | ret tail ih =>
    intro s last v frame linked block
    obtain ⟨mid, step, rest⟩ := Check.checkBlock_step (errorEdges_quiet frame.quiet).1 (errorEdges_quiet frame.quiet).2.2.2 (by simp [Stmt.refCalls]) block
    obtain ⟨final, t, exit⟩ := checkedBareReturn origin (frame.reset _).alone step
    generalize mid.changes = k at final
    subst mid
    obtain ⟨dead, w, lastFrame, lastLinked, paths, -⟩ := ih (v := v) (by exact frame.record rfl rfl rfl rfl) linked rest
    have dead : last.live = false := by rw [dead]; rfl
    refine ⟨by rw [dead, fallsBlock, falls]; simp, w, lastFrame, lastLinked, paths, fun live => ?_⟩
    have complete : v.uninit = [] := exitComplete (s := {s with changes := .empty}) ⟨live, frame.flow⟩
      (by simp [frame.vars]) frame.out exit
    simp only [initBody]
    intro fuel refs m rest loc val calls input safe
    rw [complete] at input
    exact (returnAfterReplacement ((input.post (.refl _ _)).finish fd setting.params setting.noDeinit setting.structs
      frame.unique input.cells input.away) fun b mem owned k t held =>
        held.destroys (owned_receiverEnv mem owned) owned k t).weaken fun _ _ h => h.elim
  | @copy fresh x _ source tail ih =>
    exact ValidInitializer.replace (e := .copy (.var x)) setting ih signature result origin ⟨⟨nofun, rfl⟩, nofun⟩
      (fun _ => by simp [Expr.refCalls, Place.refCalls]) (copyVar_mode prog x _) rfl rfl
      (fun s v frame => frame.copyReplacement ok setting.structs source)
  | @recur fresh args _ ordinary allArgs forwards fields tail ih =>
    have plain := Untouched.opArgs_plain prog _ args (params := ps)
      (opActuals_of_initializer forwards (fun a mem plain => (allArgs a mem plain).operand))
    exact ValidInitializer.replace (e := .call name args) setting ih signature result origin ⟨⟨nofun, rfl⟩, nofun⟩
      (fun _ => Untouched.plainExpr_refs _ (by simpa [Untouched.plainExpr] using plain) _)
      (by change _ = checkExprAs prog false (.call name args)
          rw [Check.checkExprAs_call prog false args false _ false callee,
            Check.checkExprAs_call prog false args false _ false callee]) rfl rfl
      (fun s v frame => frame.recursiveReplacement ok callee found init signature setting.fragment setting.structs
        ordinary allArgs forwards fields)
  | @param fresh p e body mem mutableParam sc source tail ih =>
    intro s last v frame linked block
    obtain ⟨mid, step, later⟩ := Check.checkBlock_assignment (errorEdges_quiet frame.quiet).1 (errorEdges_quiet frame.quiet).2.2.2
      (by simp [Stmt.refCalls, Place.refCalls, source.refs]) block
    obtain ⟨mode, noList, wrong⟩ := source.mode (.var p.name)
    have noView : isView p.ty = false := by
      rcases (scalarParam_parts sc).2 with h | h <;> rw [h] <;> rfl
    obtain ⟨⟨-, checked⟩, same, nextFrame⟩ := checkedInitializerParam (frame.reset _) mem mutableParam noView
      mode noList wrong (fun _ h => h.1)
      (source.checked ok setting.fragment setting.structs setting.params ((frame.reset _).booked _)) step
    obtain ⟨ends, w, final, endLinked, paths, run⟩ := ih nextFrame linked later
    have active : mid.live = s.live := by rw [same]
    simp only [initBody]
    refine ⟨by simpa [fallsBlock, falls, active] using ends, w, final, endLinked, paths, fun live => ?_⟩
    intro fuel refs m rest loc val calls input safe
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have smaller := calls.mono (Nat.le_succ n)
      rw [execBlock]
      apply (writeInitializerParam input.cells frame.unique mem mutableParam sc source.plainValue.1 setting.structs
        (source.built ((checked ⟨live, frame.flow⟩ rfl input).2 smaller.ordinary)) refs).unwindQuiet.bind
      rintro _ state ⟨rfl, grown⟩
      have prior := input.post grown
      exact (run (active.trans live) n refs smaller (input.overwrite grown) safe).mono
        (fun _ _ result => ⟨result.1, prior.trans result.2.1, result.2.2⟩) (fun _ _ => prior.exit)
  | @cons fresh p e t body path source tail ih =>
    intro s last v frame linked block
    obtain ⟨mid, step, later⟩ := Check.checkBlock_assignment (errorEdges_quiet frame.quiet).1 (errorEdges_quiet frame.quiet).2.2.2
      (by simp [Stmt.refCalls, source.refs,
        Untouched.plainPlace_refs p (Untouched.placeRoot_plain _ _ (placeRoot_of_fieldSteps path.steps))]) block
    have typed : pathTy prog v.ty p = some t := by rw [frame.typed]; exact path.typed
    obtain ⟨mode, noList, wrong⟩ := source.mode p
    obtain ⟨-, ⟨-, checked⟩, read, update⟩ :=
      checkedDirectField (by rw [frame.named]; exact (frame.reset _).found) frame.typed (by simp [frame.out])
        (by simp [frame.out]) (by rw [frame.named]; exact path.steps) typed (frame.reset _).origins
        mode noList wrong (fun _ h => h.1)
        (source.checkedFilled ok setting.fragment setting.structs setting.params ((frame.reset _).booked _) path) step
    let w := receiverAssigned prog v (splitPlace p).2
    have assigned : PartsLinked prog 0 w :=
      assigned_linked ok setting.structs.named linked read
    obtain ⟨ends, u, final, endLinked, paths, run⟩ :=
      ih ((frame.reset _).set (w := w) rfl rfl rfl (receiverAssigned_still frame.still) update) assigned later
    have active : mid.live = s.live := by rw [update]
    have within : PendingWithin v.uninit w.uninit := fun _ mem => initPart_covered mem
    simp only [initBody]
    refine ⟨by simpa [fallsBlock, falls, active] using ends, u, final, endLinked, within.trans paths, fun live =>
      InitializerRuns.cons (active := true) (fun _ => run (active.trans live)) ?_⟩
    intro n refs m rest loc val calls input safe
    obtain ⟨runs, filled⟩ := checked ⟨live, frame.flow⟩ rfl
    obtain ⟨prior, value⟩ := runs input
    apply (writeReceiverField ok path (frame.typed ▸ read) source.plainValue.1 setting.structs filled input.slot input.ready prior input.away (source.built (value calls.ordinary)) refs).noReturn.weaken
    rintro _ _ ⟨rfl, next, held, filled⟩
    have pending : w.uninit = initPart prog v.uninit (.struct name) (splitPlace p).2 :=
      congrArg (fun t => initPart prog v.uninit t (splitPlace p).2) frame.typed
    rw [← pending] at filled
    refine ⟨rfl, ⟨rfl, next, filled, held⟩, ?_⟩
    intro x slot permit
    have lt := (getElem?_eq_some_iff.mp input.slot).choose
    have same := (held.outside (by simpa using lt) fun b mem => input.away b (mem_of_named mem)).trans
      (Array.getElem?_setIfInBounds_self_of_lt lt)
    cases Option.some.inj (slot.symm.trans same)
    have complete : w.uninit = [] := assigned_complete linked permit
    rw [complete] at filled
    exact .inr (filled.whole ok setting.structs)
  | branch test _ _ rest l r tail => exact .branch setting test l r tail
  | loop test inner _ bodyRun tail => exact .loop setting test inner.quiet.2 bodyRun tail

/-- At the final exit, validation requires the receiver to be complete. -/
theorem InitializerWrites.run (writes : InitializerWrites prog name ps fresh body)
    {sd : StructDecl} (setting : InitializerSetting prog ps) (callee : OrdinaryCallee name)
    (found : Check.Declares prog name sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none) (live : s.live = true) (frame : ReceiverFrame name ps s receiver)
    (linked : PartsLinked prog 0 receiver) (safe : ReceiverSafe prog name receiver val)
    (block : (checkBlock prog fd body).run s = .ok ((), last))
    (exit : last.live = true → ∃ after, (checkExit prog).run last = .ok ((), after))
    (input : InitializerInput prog name ps fresh receiver.uninit rest loc val m.store)
    {fuel : Nat} (calls : InitializerCalls prog name fuel) (refs : Bool) :
    Executes (execBlock prog fuel refs (receiverEnv name loc rest) (initBody [] body)) m
      (InitializerPost prog name [] rest loc m.store) (fun _ => InitializerExit prog name rest loc m.store) := by
  obtain ⟨_, w, final, _, _, run⟩ := writes.valid setting callee found init signature result origin frame linked block
  apply (run live fuel refs calls input safe).weaken
  rintro env store ⟨live, done, _⟩
  obtain ⟨after, pass⟩ := exit live
  rw [exitComplete (final.strict live) (by simp [final.vars]) final.out pass] at done
  exact done

/-- The selected explicit initializer satisfies the body obligation of
`evalInitializer` with call safety one fuel level below the bound.
The proof derives completeness from validation at each exit. -/
theorem safeInitializerWrites {sd : StructDecl} {params : List Param} {fuel : Nat}
    (setting : InitializerSetting prog params) (callee : OrdinaryCallee sd.name) (found : Check.Declares prog sd.name sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__") (calls : OpFunctions prog → SafeCalls prog (fuel - 1))
    (writes : InitializerWrites prog sd.name params (!sd.fields.isEmpty) fd.body) :
    SafeInitializerBody prog sd fd fuel := by
  have ⟨ok, _, noDeinit, structs, each⟩ := setting
  obtain ⟨unique, result, origin, last, block, exit⟩ := accepted_initializer_block structs ok found init (by
    rw [signature]
    exact List.forall_mem_cons.mpr ⟨holdsPointer_struct found.2, fun p mem => plainParam (each p mem)⟩)
  rw [signature, List.map_cons] at unique
  have unique := markedNames
    (fun p mem => structs.unmarkedInit sd found.mem fd init p (by rw [signature]; exact List.mem_cons_of_mem _ mem)) unique
  let v := initSelfState ⟨.out, "self", .struct sd.name⟩ (fieldless prog (.struct sd.name))
  have notSelf : ∀ p ∈ params, p.name ≠ "self" := fun p mem eq =>
    (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1 (eq ▸ List.mem_map_of_mem mem)
  have frame : ReceiverFrame sd.name params (funStart prog fd .flow) v := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, unique, rfl,
      fun p mem => ⟨fun u k eq => ?_, plainParam (each p mem)⟩, holdsPointer_struct found.2, rfl⟩
    rotate_left
    · rcases each p mem with scalar | struct
      · rcases (scalarParam_parts scalar).2 with h | h <;> rw [h] at eq <;> cases eq
      · obtain ⟨S, h⟩ := structParam_ty struct
        rw [h] at eq
        cases eq
    exact bodyStates_initializer named signature notSelf
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro n lt m rest loc blank cells away slot ready empty
    rw [signature, List.tail_cons] at cells
    have linked : PartsLinked prog 0 v := by
      simp only [v, initSelfState]
      split
      · exact PartsLinked.whole prog 0 "self" (.struct sd.name) .constructing
      · exact PartsLinked.blank prog 0 "self" (.struct sd.name) .constructing
    have started : ReceiverPathReady prog (.struct sd.name) v.uninit blank := by
      simp only [v, initSelfState]
      split
      · next fields =>
        simp only [fieldless, found.found, Option.any_some] at fields
        have whole := ((initialReceiver found ready empty).resolve_left (by simp [empty, fields])).1
        exact ⟨WholeValue.initializerValue whole, fun _ missing => absurd missing (initializedPath_not_blank _ _ whole.initialized)⟩
      · exact ready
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
        cases selected.unique found
        cases Option.some.inj (chosen.symm.trans init)
        exact ⟨named, ih k lt (fun fragment => (ordinary fragment).mono (Nat.sub_le _ _))⟩
      exact writes.run setting callee found init signature result origin rfl frame linked safe block
        (fun live => exit live writes.quiet.1) ⟨cells, away, slot, started, fun fresh => empty.trans fresh⟩ smaller _
    · intro k env state _ done
      exact done.cleanup fd k each noDeinit structs unique cells away
    · rintro _ _ (⟨_, w, ready, held, bindings, _⟩ | ⟨w, ready, held, bindings, _⟩) <;>
        exact ⟨w, ready, held, bindings.borrowed⟩

/-- Using the validated body at a construction site discharges the
initializer premise at both reads of the completed receiver. -/
theorem evalInitializerWrites {sd : StructDecl} {params : List Param} {vars : List VarState}
    {env : Env} {args : List Expr} {n : Nat}
    (setting : InitializerSetting prog params) (callee : OrdinaryCallee sd.name) (found : Check.Declares prog sd.name sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__")
    (writes : InitializerWrites prog sd.name params (!sd.fields.isEmpty) fd.body)
    (argsRun : ArgsRun prog vars env {fd with params} args)
    (calls : SafeCalls prog n) (frame : ScalarFrame prog m.store vars env) :
    Executes (evalCall prog (n + 1) env (.call sd.name args) [] [] [] false) m
      (fun r store => (∃ w, r = .value w ∧ WholeValue prog (.struct sd.name) w) ∧
        Overwrites env m.store store) :=
  evalInitializer setting.ok setting.structs callee found init named signature setting.params argsRun calls
    (safeInitializerWrites setting callee found init signature named
      (fun _ => calls.mono (Nat.sub_le _ _)) writes) frame

end MojoGrimoire.Soundness
