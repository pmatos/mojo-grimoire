import MojoGrimoireProofs.Soundness.Ended.CallEnd
import MojoGrimoireProofs.Soundness.Ended.Printing

/-!
The steps of a call of a function of the program, and of `print`.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

omit [NoCopies prog] in
/-- What a call of a function of the program does. -/
theorem evalCall_fun {f : Name} {args : List Expr} {fd : FunDecl} (plain : plainCallee prog f = true)
    (pre early post : List Place) (temps : tempsList args = [] ∨ post = [])
    (k : findFun prog f = some fd) (origin : fd.origin = none) (ins : ∀ prm ∈ fd.params, prm.conv ≠ .out)
    (backs : backsIn prog env fd.params args = false) (d : Bool) (n : Nat) :
    ∃ (hid : CallTemps) (raised : List Pending → List Arg → EvalM Unit), NoTemps hid ∧ evalCall prog (n + 1) env
      (.call f args) pre early post d = nested 1 (do
      let ps ← evalArgs prog n env fd.params args [] f
      let as ← loadArgs prog n env ps
      dropAll prog n env pre
      let r ← callFun prog n fd as
        (fun r => Interp.finishCall (destroy prog n) (dropAll prog n env) early [] (d && !fd.raises) hid [] 0 ps (Pure.pure r.owned)) (raised ps)
      dropAll prog n env post
      Pure.pure (if d && !fd.raises && r matches .value _ then .value .none else r)) := by
  simp only [plainCallee, Bool.and_eq_true] at plain
  have struct : calleeStruct prog f = none := by simpa using plain.1.1.1.1
  have method : calleeMethod f = none := by simpa using plain.1.1.1.2.1
  have turns : (calleeTurns f).1 = [] := by simpa using plain.1.1.2
  have callee : findCallee prog f = some fd := by unfold findCallee; rw [k]
  have params : Interp.callParams fd args = fd.params := by
    unfold Interp.callParams Interp.inPlace
    rw [origin]
    exact List.filter_eq_self.mpr fun prm hp => by simpa using ins prm hp
  have writes : Interp.writesBack prog env (.call f args) = false := by
    unfold Interp.writesBack
    simp only [struct, callee, Option.any_some, params, backs]
  have operands : operandTurns f = [] := by
    unfold operandTurns
    rw [turns]
    split
    · rename_i r; unfold reflectedCallee at r; rw [method] at r; cases r
    · rfl
  refine ⟨callTemps (.call f args) post, fun ps => finishRaised (destroy prog n) (·.filterM (diesRaised env) >>= dropAll prog n env)
    (.call f args) early ([] ++ post) (callTemps (.call f args) post) [] 0 ps, callTemps_none temps, ?_⟩
  have keep : post.filter (!((callTemps (.call f args) post).filled ++ (callTemps
      (.call f args) post).shown).flatten.contains ·) = post := by
    rw [(callTemps_none temps).flat]
    exact List.filter_eq_self.mpr fun _ _ => rfl
  have dies : Interp.diesFirst prog env (.call f args) = !fd.raises := by simp only [Interp.diesFirst, raisesAtTop, k]
  rw [evalCall]
  simp only [writes, dies, keep, lateDrops, callEnds, struct, callee, params, operands, turns, callTurned, turnsAfter, List.isEmpty_nil, ite_true,
    Bool.false_eq_true, ite_false]
  rfl

omit [NoCopies prog] in
/-- What a call of `print` does. -/
theorem evalCall_print {args : List Expr} (plain : plainCallee prog "print" = true) (unmarked : Unmarked args)
    (pre early post : List Place)
    (temps : tempsList args = [] ∨ post = [])
    (k : findFun prog "print" = none) (d : Bool) (n : Nat) :
    ∃ hid, NoTemps hid ∧ evalCall prog (n + 1) env (.call "print" args) pre early post d = nested 1 (do
      turn
      let w ← writtenParts (evalOperand prog n env) (loadOperand prog n env) args (loadGetter prog n env) .buffer
      writeText 1 (w.1 " " "\n")
      destroyWritten (loadGetter prog n env) w.2
      dropAll prog n env pre
      Interp.finishCall (destroy prog n) (dropAll prog n env) early [] d hid [] 0 [] (Pure.pure .none) []
      dropAll prog n env post
      Pure.pure (.value .none)) := by
  simp only [plainCallee, Bool.and_eq_true] at plain
  have struct : calleeStruct prog "print" = none := by simpa using plain.1.1.1.1
  have method : calleeMethod "print" = none := by simpa using plain.1.1.1.2.1
  have turns : (calleeTurns "print").1 = [] := by simpa using plain.1.1.2
  have callee : findCallee prog "print" = none := by unfold findCallee; rw [k, method]
  have writes : Interp.writesBack prog env (.call "print" args) = false := by
    unfold Interp.writesBack
    simp only [struct, callee, Option.any_none]
  refine ⟨callTemps (.call "print" args) post, callTemps_none temps, ?_⟩
  have keep : post.filter (!((callTemps (.call "print" args) post).filled ++ (callTemps
      (.call "print" args) post).shown).flatten.contains ·) = post := by
    rw [(callTemps_none temps).flat]
    exact List.filter_eq_self.mpr fun _ _ => rfl
  have noWrite : Check.writesText "print" = false := by decide +kernel
  have noString : ("print" == "String") = false := rfl
  have dies : Interp.diesFirst prog env (.call "print" args) = true := by
    simp only [Interp.diesFirst, raisesAtTop, k, struct, Option.any_none, Bool.not_false]
  rw [evalCall]
  simp only [writes, dies, Bool.and_true, keep, lateDrops, callEnds, struct, callee, turns, writingResult, noWrite, noString, printLine_unmarked unmarked,
    Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
  congr 1
  funext r
  cases d <;> rfl

end MojoGrimoire.Soundness.Ended
