import MojoGrimoire.Soundness.InitializerAtom
import MojoGrimoire.Soundness.InitializerRead
import MojoGrimoire.Soundness.InitializerEntry
import MojoGrimoire.Soundness.InitializerConstruct
import MojoGrimoire.Soundness.InitializerConstructCheck

/-!
Straight-line construction from validated field assignments. The first
write to an empty receiver may install a fieldwise construction. A scalar
write may use an initialized field of the receiver and may overwrite an
earlier write. The grammar imposes no initialization or exit test of its
own. Those facts come from the successful validation of the body.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Sources for a write to `self`. A struct construction is permitted
when the receiver is known to be empty. This makes the old target empty
even when it is a struct with storage for several fields. -/
inductive InitializerSource (prog : Program) (name : Name) (ps : List Param) : Bool → Expr → Ty → Prop where
  | atom {fresh e t} (a : InitializerAtom ps e t) : InitializerSource prog name ps fresh e t
  | read {fresh p t} (path : ReceiverField prog name p t) (scalar : t = .int ∨ t = .bool) :
      InitializerSource prog name ps fresh (.place p) t
  | construct {f args sd} (found : findStruct prog f = some sd)
      (noInit : sd.init = none) (fieldwise : sd.fieldwiseInit = true)
      (len : args.length = sd.fields.length)
      (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → InitializerAtom ps a t) :
      InitializerSource prog name ps true (.call f args) (.struct f)

/-- A sequence of receiver writes. Only the first may rely on the
receiver being entirely empty. -/
inductive InitializerWrites (prog : Program) (name : Name) (ps : List Param) : Bool → List Stmt → Prop where
  | nil {fresh} : InitializerWrites prog name ps fresh []
  | cons {fresh p e t body} (path : ReceiverField prog name p t)
      (source : InitializerSource prog name ps fresh e t)
      (tail : InitializerWrites prog name ps false body) :
      InitializerWrites prog name ps fresh (.assign p e :: body)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool} {p : Place} {e : Expr}
  {t : Ty} {s last : Check.State} {receiver : VarState} {m : Machine} {rest : Env} {loc : Nat}
  {val : Value} {fd : FunDecl} {body : List Stmt}

theorem InitializerSource.mode (source : InitializerSource prog name ps fresh e t) (p : Place) :
    checkExprAs prog false e false (some p) = checkExpr prog e ∧
      listUnknown e = false ∧ wrongIntLiteral e = none := by
  cases source with
  | construct =>
    exact ⟨by rw [Check.checkExpr_asValue, Check.checkExprAs_call, Check.checkExprAs_call], rfl, rfl⟩
  | read => exact ⟨by rw [Check.checkExpr_asValue, Check.checkExprAs_place, Check.checkExprAs_place], rfl, rfl⟩
  | atom a =>
    cases a <;> refine ⟨?_, rfl, rfl⟩ <;> rw [Check.checkExpr_asValue] <;>
      first | rw [Check.checkExprAs_int, Check.checkExprAs_int]
            | rw [Check.checkExprAs_bool, Check.checkExprAs_bool]
            | rw [Check.checkExprAs_place, Check.checkExprAs_place]

/-- Every validated source evaluates to a whole value of the target
type without changing the prior receiver or parameter cells. -/
theorem InitializerSource.checked (source : InitializerSource prog name ps fresh e t)
    (ok : checkProgram prog = .ok ()) (frame : ReceiverFrame name ps s receiver)
    (cells : ParamCells prog ps m.store rest)
    (slot : m.store[loc]? = some val) (ready : ReceiverPathReady prog (.struct name) receiver.uninit val)
    (empty : fresh = true → val.empty = true) :
    CheckReads (checkExpr prog e) s (fun _ =>
      (val.empty = true ∨ t = .int ∨ t = .bool) ∧
      ∀ n, Gives (evalExpr prog n (receiverEnv name loc rest) e) m (WholeValue prog t)) := by
  cases source with
  | atom a =>
    have run := a.value cells frame.unique name loc
    cases a with
    | int k => rw [Check.checkExpr_asValue, Check.checkExprAs_int]; exact CheckReads.pure _ ⟨.inr (.inl rfl), run⟩
    | bool b => rw [Check.checkExpr_asValue, Check.checkExprAs_bool]; exact CheckReads.pure _ ⟨.inr (.inr rfl), run⟩
    | @param prm mem sc =>
      have scalar := (scalarParam_parts sc).2
      have read := copyPlaceFields (prog := prog) (frame.param mem) (paramState_scalar sc).2.2.1.notAlias
        (p := .var prm.name) (steps := []) rfl (by rw [Check.paramState_ty]; rfl) scalar
      rw [Check.checkExpr_asValue, ScalarCheck.scalarCheckVariableCopy]
      exact read.weaken fun _ _ => ⟨.inr scalar, run⟩
  | read path scalar =>
    exact (frame.read path scalar).weaken fun _ filled =>
      ⟨.inr scalar, readReceiverField ok path scalar slot ready filled rest⟩
  | @construct f args sd found noInit fieldwise len each =>
    have simple : ∀ a ∈ args, (∃ i, a = .int i) ∨ (∃ b, a = .bool b) ∨ ∃ x, a = .place (.var x) := by
      intro a mem
      obtain ⟨u, paired⟩ := exists_zip_of_mem_left
        (ys := sd.fields.map (·.2)) (by simpa using len) mem
      cases each a u paired <;> simp
    apply (checkedInitializerConstruct frame.strict found noInit fieldwise simple).weaken
    intro _ _
    exact ⟨.inl (empty rfl), initializerConstruct found noInit len
      (fun a u mem => (each a u mem).operand cells frame.unique name loc)⟩

theorem InitializerWrites.plain (writes : InitializerWrites prog name ps fresh body) :
    noValueReturn body = true ∧ exitOutside body = none := by
  induction writes with
  | nil => exact ⟨by simp [noValueReturn], Check.exitOutside_nil⟩
  | cons _ _ _ ih => simpa only [noValueReturn, Check.exitOutside_assignment] using ih

/-- A validated sequence reaches the exit with no pending receiver
paths. Between statements the store differs only at the receiver. -/
theorem InitializerWrites.run (writes : InitializerWrites prog name ps fresh body)
    (ok : checkProgram prog = .ok ()) (frame : ReceiverFrame name ps s receiver)
    (block : (checkBlock prog fd body).run s = .ok ((), last))
    (exit : last.live = true → ∃ after, (checkExit prog).run last = .ok ((), after))
    (cells : ParamCells prog ps m.store rest) (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (slot : m.store[loc]? = some val) (ready : ReceiverPathReady prog (.struct name) receiver.uninit val)
    (empty : fresh = true → val.empty = true) (fuel : Nat) (refs : Bool) :
    Executes (execBlock prog fuel refs (receiverEnv name loc rest) body) m (fun env store =>
      env = receiverEnv name loc rest ∧ ∃ w, ReceiverPathReady prog (.struct name) [] w ∧
        store = m.store.setIfInBounds loc w) := by
  induction writes generalizing s receiver m val fuel with
  | nil =>
    rw [Check.checkBlock_nil] at block
    cases block
    obtain ⟨after, pass⟩ := exit frame.strict.1
    have active := Check.initializerExitActive frame.strict.1 frame.strict.2
    have member : receiver ∈ last.vars := by simp [frame.vars]
    have complete := (ReceiverPreservation.bindings_of_exit prog last active frame.ending () after pass
      receiver member).1 (by rw [frame.out]; rfl)
    rw [complete.1] at ready
    have same : m.store = m.store.setIfInBounds loc val := by
      obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp slot
      simp [Array.setIfInBounds, lt, ← eq]
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact Executes.pure ⟨rfl, val, ready, same⟩
  | @cons fresh p e t body path source tail ih =>
    obtain ⟨mid, step, later⟩ := Check.checkBlock_assignment block
    have typed : typeOfPath prog receiver.ty p = some t := by rw [frame.typed]; exact path.typed
    obtain ⟨mode, noList, wrong⟩ := source.mode p
    have checks := source.checked ok frame.reset cells slot ready empty
    obtain ⟨w, same, ty, out, pending, ⟨prior, value⟩, update⟩ :=
      checkedInitializerAssign frame.reset.found frame.out path.steps path.field typed frame.reset.origins
        mode noList wrong checks step
    have nextFrame := frame.reset.set same ty out update
    rw [frame.typed] at pending
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [execBlock]
      apply (writeReceiverField ok path slot ready prior value n refs).bind
      rintro _ state ⟨rfl, next, held, filled⟩
      have slot' : state.store[loc]? = some next := by
        rw [held]
        exact Array.getElem?_setIfInBounds_self_of_lt (getElem?_eq_some_iff.mp slot).choose
      have cells' : ParamCells prog ps state.store rest := by rw [held]; exact cells.setReceiver away next
      rw [← pending] at filled
      apply (ih nextFrame later cells' slot' filled (by simp) n).weaken
      rintro env store ⟨rfl, final, done, result⟩
      rw [held, Array.setIfInBounds_setIfInBounds] at result
      exact ⟨rfl, final, done, result⟩

/-- The selected explicit initializer satisfies the body obligation of
`evalInitializer` at every fuel. No premise assumes the receiver is
initialized during validation or complete at exit. -/
theorem safeInitializerWrites {sd : StructDecl} {params : List Param} {fuel : Nat}
    (ok : checkProgram prog = .ok ()) (found : findStruct prog sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__") (each : ∀ p ∈ params, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog)
    (writes : InitializerWrites prog sd.name params (!sd.fields.isEmpty) fd.body) :
    SafeInitializerBody prog sd fd fuel := by
  obtain ⟨unique, last, block, exit⟩ := accepted_initializer_block ok found init
  rw [signature, List.map_cons] at unique
  let v := paramState ⟨.out, "self", .struct sd.name⟩
  have frame : ReceiverFrame sd.name params (funStart prog fd .flow) v := by
    refine ⟨?_, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, unique⟩
    simp [funStart, bodyStates_initializer named, signature, v]
  intro n _ m rest loc blank cells away slot ready empty
  rw [signature, List.tail_cons] at cells
  rw [initReturns_of_noValueReturn fd writes.plain.1]
  let completed := fun store => ∃ w, ReceiverPathReady prog (.struct sd.name) [] w ∧
    Confined rest rest (m.store.setIfInBounds loc w) store ∧ Borrowed prog rest store
  refine (runBody_of_block (ret := fun _ _ => False) (done := completed)
    (post := fun env store => env = receiverEnv sd.name loc rest ∧ ∃ w,
      ReceiverPathReady prog (.struct sd.name) [] w ∧ store = m.store.setIfInBounds loc w)
    n ?_ ?_).weaken ?_
  · intro k _
    exact writes.run ok frame block (fun live => exit live writes.plain.2)
      cells away slot ready (fun fresh => empty.trans fresh) k _
  · rintro k _ state _ ⟨rfl, w, done, held⟩
    rw [destroyOwned_receiver]
    have after : ParamCells prog params state.store rest := by rw [held]; exact cells.setReceiver away w
    have ordinary := ParamCells.frame (fd := {fd with params}) .flow after each
      (List.nodup_cons.mp unique).2 noDeinit
    apply (destroyOwnedScalar ordinary k).weaken
    rintro _ store ⟨clean, confined⟩
    rw [held] at confined
    exact ⟨w, done, confined, clean.borrowed⟩
  · rintro _ _ (⟨_, done⟩ | impossible)
    · exact done
    · exact impossible.elim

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
    (safeInitializerWrites ok found init signature named each frame.noDeinit writes) frame

end MojoGrimoire.Soundness
