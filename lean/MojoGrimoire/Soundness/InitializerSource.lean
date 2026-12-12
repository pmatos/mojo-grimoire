import MojoGrimoire.Check.InitializerControl
import MojoGrimoire.Check.KeepFragments
import MojoGrimoire.Soundness.InitializerAtom
import MojoGrimoire.Soundness.InitializerRead
import MojoGrimoire.Soundness.InitializerEntry
import MojoGrimoire.Soundness.InitializerConstruct
import MojoGrimoire.Soundness.InitializerConstructCheck
import MojoGrimoire.Soundness.InitializerParamCheck
import MojoGrimoire.Soundness.InitializerEffectCheck

/-!
Scalar sources for initializer assignments and conditions. Their validation
derives a guarantee for every matching input store, so both arms of an
alternative and even the body of a loop that runs zero times can be
validated before any particular execution is considered.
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
  | effect {fresh e t} (fragment : OpFunctions prog)
      (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
      (expr : InitializerExpr prog name ps e) (scalar : t = .int ∨ t = .bool) :
      InitializerSource prog name ps fresh e t
  | construct {f args sd} (found : findStruct prog f = some sd)
      (noInit : sd.init = none) (fieldwise : sd.fieldwiseInit = true)
      (len : args.length = sd.fields.length)
      (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → InitializerAtom ps a t) :
      InitializerSource prog name ps true (.call f args) (.struct f)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool} {p : Place} {e : Expr}
  {t : Ty} {s last : Check.State} {receiver : VarState}

/-- The destination of a write in this grammar is scalar or a struct.
A function conversion can never establish a match for it. -/
theorem InitializerSource.noConv (source : InitializerSource prog name ps fresh e t) (u : Ty) :
    fnConverts u t = false := by
  cases source with
  | atom a =>
    cases a with
    | int => exact fnConverts_int _
    | bool => exact fnConverts_bool _
    | param _ sc =>
      rcases (scalarParam_parts sc).2 with h | h <;> rw [h] <;> cases u <;> rfl
  | read _ scalar | effect _ _ _ scalar => rcases scalar with rfl | rfl <;> cases u <;> rfl
  | construct => cases u <;> rfl

/-- Every source admitted by the initializer rules is a plain operand.
This holds even on paths that cannot be executed. -/
theorem InitializerSource.plain (source : InitializerSource prog name ps fresh e t) :
    Untouched.plainExpr e = true := by
  cases source with
  | atom a => cases a <;> rfl
  | read path _ =>
    rw [Untouched.plainExpr]
    exact Untouched.placeRoot_plain _ _ (placeRoot_of_fieldSteps path.steps)
  | effect _ _ expr _ => exact Untouched.opExpr_plain _ _ _ expr.operand
  | @construct f args sd _ _ _ len each =>
    rw [Untouched.plainExpr, Untouched.plainArgs_iff]
    intro a mem
    obtain ⟨u, paired⟩ := exists_zip_of_mem_left
      (ys := sd.fields.map (·.2)) (by simpa using len) mem
    cases each a u paired <;> rfl

theorem InitializerSource.mode (source : InitializerSource prog name ps fresh e t) (p : Place) :
    checkExprAs prog false e false (some p) = checkExpr prog e ∧
      listUnknown e = false ∧ wrongIntLiteral e = none := by
  cases source with
  | effect _ _ expr _ =>
    have plain := Untouched.opExpr_plain _ _ _ expr.operand
    exact ⟨ScalarCheck.scalarExprModes (opArg_of_expr expr.operand) false false _ false,
      Untouched.plainExpr_listUnknown plain, Untouched.plainExpr_wrongIntLiteral plain⟩
  | construct =>
    exact ⟨by rw [Check.checkExpr_asValue, Check.checkExprAs_call, Check.checkExprAs_call], rfl, rfl⟩
  | read => exact ⟨by rw [Check.checkExpr_asValue, Check.checkExprAs_place, Check.checkExprAs_place], rfl, rfl⟩
  | atom a =>
    cases a <;> refine ⟨?_, rfl, rfl⟩ <;> rw [Check.checkExpr_asValue] <;>
      first | rw [Check.checkExprAs_int, Check.checkExprAs_int]
            | rw [Check.checkExprAs_bool, Check.checkExprAs_bool]
            | rw [Check.checkExprAs_place, Check.checkExprAs_place]

/-- The state before evaluating a source or entering a block. -/
structure InitializerInput (prog : Program) (name : Name) (ps : List Param)
    (fresh : Bool) (paths : List Path) (rest : Env) (loc : Nat) (val : Value) (store : Array Value) : Prop where
  cells : ParamCells prog ps store rest
  away : ∀ b ∈ rest, b.2.ref.loc ≠ loc
  slot : store[loc]? = some val
  ready : ReceiverPathReady prog (.struct name) paths val
  empty : fresh = true → val.empty = true

/-- All smaller evaluations yield a whole value and affect only
ordinary scalar parameters among the old cells. -/
def InitializerValueRuns (prog : Program) (name : Name) (ps : List Param) (fresh : Bool)
    (paths : List Path) (e : Expr) (t : Ty) : Prop :=
  ∀ ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerInput prog name ps fresh paths rest loc val m.store →
    (val.empty = true ∨ t = .int ∨ t = .bool) ∧
    ∀ {fuel : Nat}, (OpFunctions prog → SafeCalls prog fuel) →
    ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) m
      (fun w store => WholeValue prog t w ∧ Overwrites rest m.store store)

/-- Every validated source evaluates to a whole value of the target
type. Evaluating it may overwrite ordinary scalar parameter cells,
but leaves the receiver in place. -/
theorem InitializerSource.checked (source : InitializerSource prog name ps fresh e t)
    (ok : checkProgram prog = .ok ()) (frame : ReceiverFrame name ps s receiver) :
    CheckReads (checkExpr prog e) s (fun actual => actual = t →
      InitializerValueRuns prog name ps fresh receiver.uninit e t) := by
  cases source with
  | atom a =>
    have run (scalar : t = .int ∨ t = .bool) :
        InitializerValueRuns prog name ps fresh receiver.uninit e t :=
      fun _ _ _ _ input => ⟨.inr scalar, fun _ n _ => (a.value input.cells frame.unique name _ n).exec⟩
    cases a with
    | int k =>
      rw [Check.checkExpr_asValue, Check.checkExprAs_int]
      exact CheckReads.pure _ fun _ => run (.inl rfl)
    | bool b =>
      rw [Check.checkExpr_asValue, Check.checkExprAs_bool]
      exact CheckReads.pure _ fun _ => run (.inr rfl)
    | @param prm mem sc =>
      have scalar := (scalarParam_parts sc).2
      have read := copyPlaceFields (prog := prog) (frame.param mem) (paramState_scalar sc).2.2.1.notAlias
        (p := .var prm.name) (steps := []) rfl (by rw [Check.paramState_ty]; rfl) scalar
      rw [Check.checkExpr_asValue, ScalarCheck.scalarCheckVariableCopy]
      exact read.weaken fun _ _ _ => run scalar
  | read path scalar =>
    exact (frame.read path scalar false).weaken fun _ ⟨_, filled⟩ _ _ _ _ _ input =>
      ⟨.inr scalar, fun _ n _ => (readReceiverField ok path scalar input.slot input.ready filled _ n).exec⟩
  | effect fragment ordinary expr scalar =>
    apply (expr.checked fragment frame ordinary false).weaken
    rintro _ typed rfl m rest loc val input
    refine ⟨.inr scalar, ?_⟩
    intro fuel calls n lt
    have locals := frame.operands ok (noDeinit_of fragment.1)
      (fun p mem => (ordinary p mem).1) input.cells input.away input.slot input.ready
    have value : ValueTy _ := scalar.imp_right Or.inl
    have run := evalScalarTyped (typed.strict frame.strict) value n m
      ((calls fragment).mono (Nat.le_of_lt lt)) locals
    exact run.value.weaken fun _ _ ⟨w, grown⟩ =>
      ⟨.scalar (w.scalar scalar), grown.withoutReceiver input.slot input.ready⟩
  | @construct f args sd found noInit fieldwise len each =>
    have simple : ∀ a ∈ args, (∃ i, a = .int i) ∨ (∃ b, a = .bool b) ∨ ∃ x, a = .place (.var x) := by
      intro a mem
      obtain ⟨u, paired⟩ := exists_zip_of_mem_left
        (ys := sd.fields.map (·.2)) (by simpa using len) mem
      cases each a u paired <;> simp
    apply (checkedInitializerConstruct frame.strict found noInit fieldwise simple).weaken
    intro _ _ _ m rest loc val input
    exact ⟨.inl (input.empty rfl), fun _ n _ => (initializerConstruct found noInit len
      (fun a u mem => (each a u mem).operand input.cells frame.unique name loc) n).exec⟩

/-- A validated initializer condition can be evaluated at Boolean
type with the receiver and its pending paths unchanged. -/
theorem InitializerSource.condition (source : InitializerSource prog name ps fresh e .bool)
    (ok : checkProgram prog = .ok ()) (frame : ReceiverFrame name ps s receiver)
    (test : (checkCond prog e).run s = .ok ((), last)) :
    ReceiverFrame name ps last receiver ∧ InitializerValueRuns prog name ps fresh receiver.uninit e .bool := by
  have check : CheckReads (checkCond prog e) s
      (fun _ => InitializerValueRuns prog name ps fresh receiver.uninit e .bool) := by
    rw [Check.checkCond_eq]
    apply CheckReads.bind (source.checked ok frame)
    intro t run
    have need : CheckReads (expect .bool t) s
        (fun _ => InitializerValueRuns prog name ps fresh receiver.uninit e .bool) :=
      (ScalarCheck.expectSame .call .bool t (fnConverts_bool _)).weaken fun _ eq => run eq
    dsimp only
    split
    · exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => need)
    · exact need
  obtain ⟨same, run⟩ := check s.changes () last test
  refine ⟨?_, run⟩
  rw [same]
  exact ⟨frame.vars, frame.named, frame.typed, frame.out, frame.strict, frame.ending, frame.unique, frame.quiet⟩

end MojoGrimoire.Soundness
