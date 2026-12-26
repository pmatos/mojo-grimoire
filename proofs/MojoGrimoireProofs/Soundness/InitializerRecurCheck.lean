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
    {v : VarState} {sd : StructDecl} {fd : FunDecl} {args : List Expr} (callee : OrdinaryCallee name)
    (found : Check.Declares prog name sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (fragment : OpFunctions prog) (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
    (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
    (forwards : initializerForward prog name ps args ps = true)
    (fields : ∀ a prm, (a, prm) ∈ args.zip ps → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g)) :
    CheckReads (checkExpr prog (.call name args)) s
      (fun t => t = .struct name ∧ (Strict s → ∀ env, ArgsRun prog s.vars env {fd with params := ps} args)) := by
  have ops := opActuals_of_initializer forwards (fun a mem plain => (each a mem plain).operand)
  have noElem : NoMutableElement args ps :=
    fun a _ mem _ => initializerArg_noIndex (each a (List.of_mem_zip mem).1)
  have sig := Check.callSig_initializer callee found init signature
  change CheckReads (checkExprAs prog false (.call name args)) s _
  rw [Check.checkExprAs_plainCall prog false args false none false callee (fragment.2.2.2.refs name)]
  dsimp only
  split
  all_goals (apply CheckReads.bind (resolveCalleeReads prog name _ s); intro _ _)
  all_goals (try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _))
  all_goals
    apply CheckReads.bind (requireInPlaceReads _ _ s)
    intro _ _
    apply CheckReads.bind (CheckReads.ofReadOnly (CallInput.reject_called_state _ _ _) s)
    intro _ _
    rw [sig]
    dsimp only
    have plain : ∀ p ∈ ps, holdsPointer p.ty = false := fun p mem => plainParam (ordinary p mem).1
    refine CheckReads.bind (checkOptionsReads prog name _ s) fun _ _ => ?_
    rw [Check.settledSig_plain prog none _ (holdsPointer_struct callee.unheld) plain, pure_bind]
    refine (sigCallReads (f := name) frame.mode fragment callee ⟨none, ps, .struct name, none, false⟩
      (frame.callVars each fields) rfl (fun p mem => ((ordinary p mem).1).elim ArgParam.scalar ArgParam.struct)
      ops _ (callFit_noIndex _ _) _ _ false false noElem
      (fun a mem arg k ref =>
        (each a mem (initializerBorrow_false arg)).checked fragment (frame.booked k) ordinary ref)
      (fun a mem _ q i eq => absurd eq (initializerArg_noIndex (each a mem) q i))).weaken ?_
    rintro _ ⟨rfl, arity, typed, places, exclusive, changeable⟩
    exact ⟨rfl, fun strict env => ⟨arity, fun a prm hp direct => (typed a prm hp direct).strict strict,
      fun a prm hp direct => evalTyped ((typed a prm hp direct).strict strict),
      places, exclusive, changeable⟩⟩

end MojoGrimoire.Soundness
