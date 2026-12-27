import MojoGrimoireProofs.Soundness.InitializerClear
import MojoGrimoireProofs.Soundness.InitializerRecurCheck
import MojoGrimoireProofs.Soundness.InitializerReturn

/-!
A recursive construction uses a fresh receiver. When evaluating its
arguments the old receiver is still readable if the return mentions it,
and otherwise may already be blank. In either case the recursive call
can change only ordinary scalar parameters of the enclosing initializer.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- At the point of evaluation, both orders of a recursive return supply
a valid receiver frame and arguments for the call. -/
theorem ReceiverFrame.recursiveReplacement {name : Name} {s : Check.State} {v : VarState}
    {sd : StructDecl} {fd : FunDecl} {ps : List Param} {fresh : Bool} {args : List Expr}
    (frame : ReceiverFrame name ps s v)
    (ok : checkProgram prog = .ok ()) (callee : OrdinaryCallee name) (found : Check.Declares prog name sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (fragment : OpFunctions prog) (structs : PlainStructs prog)
    (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
    (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
    (forwards : initializerForward prog name ps args ps = true)
    (fields : ∀ a prm, (a, prm) ∈ args.zip ps → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g)) :
    CheckReads (checkExpr prog (.call name args)) s
      (fun actual => ScalarCheck.fixedTy actual = true ∧ (Strict s → actual = .struct name →
        ReplacementValue prog name ps fresh v.uninit (.call name args))) := by
  cases found.name
  apply (checkedInitializerRecur callee found init signature fragment frame ordinary each forwards fields).weaken
  rintro _ ⟨rfl, arguments⟩
  refine ⟨by simp [ScalarCheck.fixedTy, frame.bare], fun strict _ => ?_⟩
  have arguments := arguments strict
  intro store rest loc val input fuel calls state left ended same n lt
  let env := receiverEnv sd.name loc rest
  have params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true :=
    fun p mem => (ordinary p mem).1
  have prepared : ∃ w paths vars, state.store[loc]? = some w ∧
      ReceiverPathReady prog (.struct sd.name) paths w ∧
      ScalarFrame prog state.store vars env true ∧ ArgsRun prog vars env {fd with params := ps} args := by
    split at same
    · rw [same]
      exact ⟨_, _, _, input.slot, input.ready, frame.operands (m := {state with store}) ok
        (noDeinit_of fragment.1) structs params input.cells input.away input.slot input.ready, arguments env⟩
    · rename_i independent
      let w := {v with uninit := [[]]}
      let vars := ps.reverse.map paramState ++ [w]
      have reset : ReceiverFrame sd.name ps {s with vars} w :=
        ⟨rfl, frame.named, frame.typed, frame.out, frame.flow, frame.ending, frame.unique, frame.quiet, frame.views, frame.bare, frame.still⟩
      have ready : ReceiverPathReady prog (.struct sd.name) [[]] left :=
        ReceiverPathReady.blank (ended.typed input.ready.typed)
      have slot : state.store[loc]? = some left := by
        rw [same]
        exact Array.getElem?_setIfInBounds_self_of_lt (getElem?_eq_some_iff.mp input.slot).choose
      have cells : ParamCells prog ps state.store rest := by
        rw [same]
        exact input.cells.setReceiver input.away _
      exact ⟨_, _, vars, slot, ready, reset.operands (m := state) ok (noDeinit_of fragment.1)
        structs params cells input.away slot ready, (arguments env).withReceiver frame reset (by simpa using independent)⟩
  obtain ⟨_, _, _, slot, ready, locals, run⟩ := prepared
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [evalExpr]
    apply Executes.nested 1
    have made : Executes (evalResult prog n env (.call sd.name args)) state (fun r store =>
        (∃ w, r = .value w ∧ WholeValue prog (.struct sd.name) w) ∧ Overwrites env state.store store) := ?_
    apply made.bind
    rotate_left
    · cases n with
      | zero => exact Executes.out _ _
      | succ n =>
        change Executes (nested 1 (evalCall prog n env (.call sd.name args) [] [] [] false)) state _
        apply Executes.nested 1
        cases n with
        | zero => exact Executes.out _ _
        | succ k =>
          have smaller := calls.mono (show k ≤ fuel by omega)
          exact evalInitializer ok structs callee found init (smaller.recur found init).1 signature params run
            (smaller.ordinary fragment) (smaller.recur found init).2 locals
    · rintro _ _ ⟨⟨w, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨typed, grown.withoutReceiver slot ready⟩

end MojoGrimoire.Soundness
