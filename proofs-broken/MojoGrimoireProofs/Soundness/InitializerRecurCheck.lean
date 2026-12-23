import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.InitializerEffectCheck
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarEval

/-!
Arguments to a recursive construction are evaluated in the calling
initializer. Its receiver can supply initialized fields to those arguments.
The nested initializer gets a fresh receiver of its own.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Successful validation provides the argument contract for a call
of the same initializer with the receiver supplied separately. -/
theorem checkedInitializerRecur {prog : Program} {s : Check.State} {name : Name} {ps : List Param}
    {v : VarState} {sd : StructDecl} {fd : FunDecl} {args : List Expr}
    (found : findStruct prog name = some sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (fragment : OpFunctions prog) (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
    (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
    (forwards : initializerForward prog name ps args ps = true)
    (fields : ∀ a prm, (a, prm) ∈ args.zip ps → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g)) :
    CheckReads (checkExpr prog (.call name args)) s
      (fun _ => ∀ env, ArgsRun prog s.vars env {fd with params := ps} args) := by
  have mode : ScalarMode s := ⟨.inl frame.strict.2, frame.quiet⟩
  have ops := opActuals_of_initializer forwards (fun a mem plain => (each a mem plain).operand)
  have noElem : NoMutableElement args ps :=
    fun a _ mem _ => initializerArg_noIndex (each a (List.of_mem_zip mem).1)
  have sig := Check.callSig_initializer found init signature
  rw [Check.checkExpr_asValue, Check.checkExprAs_call]
  dsimp only
  split
  all_goals
    apply CheckReads.bind (resolveCalleeReads prog name _ s)
    intro _ _
    try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _)
    apply CheckReads.bind (requireInPlaceReads _ _ s)
    intro _ _
    apply CheckReads.bind (CheckReads.ofReadOnly (CallInput.reject_called_state _ _ _) s)
    intro _ _
    rw [sig]
    refine (sigCallReads (f := name) mode fragment ⟨none, ps, .struct name, none, false⟩
      (frame.callVars each fields) rfl (fun p mem => ((ordinary p mem).1).elim ArgParam.scalar ArgParam.struct)
      ops _ _ false false noElem
      (fun a mem arg => (each a mem (initializerBorrow_false arg)).checked fragment frame ordinary)).weaken ?_
    rintro _ ⟨_, arity, typed, places, exclusive, changeable⟩ env
    exact ⟨arity, fun a prm hp direct => (typed a prm hp direct).strict frame.strict,
      fun a prm hp direct => evalTyped ((typed a prm hp direct).strict frame.strict),
      places, exclusive, changeable⟩

end MojoGrimoire.Soundness
