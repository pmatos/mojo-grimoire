import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.CallCleanupCases
import MojoGrimoire.Check.Stmt
import MojoGrimoire.Check.Program

/-!
What the checker does with a call and with an expression, one case at a
time: the signature a call finds, the order in which it checks its
arguments, what it does once they are checked, the forms of expression it
checks. Proofs reach these functions through the lemmas here, and only
these lemmas unfold them
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem paramState_name (prm : Param) : (paramState prm).name = prm.name := by
  cases h : prm.conv <;> simp [paramState, h]

theorem paramState_ty (prm : Param) : (paramState prm).ty = prm.ty := by
  cases h : prm.conv <;> simp [paramState, h]

section
variable (prog : Program) (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat)

theorem checkArgs_nil :
    checkArgs prog fit callee load [] [] n m = pure [] := by rw [checkArgs]

theorem checkArgs_short (p : Param) (ps : List Param) :
    checkArgs prog fit callee load (p :: ps) [] n m = throw (fit.misfit (.arityMismatch callee n m)) := by
  rw [checkArgs] <;> (intros; simp_all)

theorem checkArgs_long (a : Expr) (args : List Expr) :
    checkArgs prog fit callee load [] (a :: args) n m = throw (fit.misfit (.arityMismatch callee n m)) := by
  rw [checkArgs] <;> (intros; simp_all)

end

theorem recheckArgs_eq (prog : Program) (args : List Expr) (ls : List (List Place × Nat)) :
    recheckArgs prog args ls = (do
      recheckLocs prog ls
      recheckLiterals prog args (ls.map (·.2))) := by
  first | (rw [recheckArgs]; done) | (rw [recheckArgs]; rfl) | (unfold recheckArgs; rfl) | (rw [recheckArgs] <;> (intros; contradiction))

/-- Arguments with no cleanup of a getter load nothing more. -/
theorem finishGetterLoads_clean (prog : Program) {es : List Expr} (order : LoadOrder) (t : Ty)
    (clean : gettersHaveCleanup prog es = false) : finishGetterLoads prog es order t = pure t := by
  simp [finishGetterLoads, clean]

/-- Outside the instantiation phase, recording an instantiated body does
nothing. -/
theorem instCall_run (prog : Program) (f : Name) {s : State} (phase : s.phase ≠ .inst) :
    (instCall prog f).run s = .ok ((), s) := by
  have ne : (s.phase == .inst) = false := by
    cases h : s.phase <;> first | rfl | exact absurd h phase
  simp [instCall, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, ne, StateT.run, pure,
    StateT.pure, Except.pure, Except.bind]

/-- A call whose signature has no origin gives its result. -/
theorem refResult_none (prog : Program) (asRef : Bool) {sig : Signature} (args : List Expr)
    (none : sig.origin = none) : refResult prog asRef sig args = pure sig.result := by
  simp [refResult, none, Signature.ownedOrigin_none none]

/-- The standard library's `len` of one argument types it, then checks and
reads it, and gives an `Int` when its type fits; of another number of
arguments it rejects. -/
theorem lenCall_eq (prog : Program) (args : List Expr) (typing : CheckM Unit) (reading : CheckM Ty) :
    lenCall prog args typing reading = (do
      let [e] := args | rejectAfter typing (.noMatchingInit .unknown)
      rejectMisfit ((← operandTy prog e).bind lenMisfit) typing
      if let some err := lenMisfit (← reading) then throw err
      deadValue prog e
      pure .int) := by
  first | (rw [lenCall]; done) | (rw [lenCall]; rfl) | (unfold lenCall; rfl) | (rw [lenCall] <;> (intros; contradiction))

theorem checkExprAs_int (prog : Program) (asRef : Bool) (n : Int) (late : Bool) (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.int n) late target arg = pure .int := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

theorem checkExprAs_bool (prog : Program) (asRef : Bool) (b : Bool) (late : Bool) (target : Option Place)
    (arg : Bool) : checkExprAs prog asRef (.bool b) late target arg = pure .bool := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

/-- A place is checked by its indices, then read by reference or copied. -/
theorem checkExprAs_place (prog : Program) (asRef : Bool) (p : Place) (late : Bool) (target : Option Place)
    (arg : Bool) : checkExprAs prog asRef (.place p) late target arg = (do checkIndices prog p; usePlace prog asRef p) := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

/-- Whether a getter is used, and which place a value is assigned to, does
not change the check of a literal, a place or an operator. -/
theorem checkExprAs_unary_modes (prog : Program) (asRef : Bool) (op : UnOp) (a : Expr) (late : Bool)
    (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.unary op a) late target arg = checkExprAs prog asRef (.unary op a) := by
  rw [checkExprAs, checkExprAs]

theorem checkExprAs_binary_modes (prog : Program) (asRef : Bool) (op : BinOp) (a b : Expr) (late : Bool)
    (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.binary op a b) late target arg = checkExprAs prog asRef (.binary op a b) := by
  rw [checkExprAs.eq_def, checkExprAs.eq_def]

/-- Whether an `and` or an `or` may give a type that lacks `__bool__`:
both operands may, the one that is no nested test asked first. Any other
binary operation, or any other expression but one with drops, may when
its form gives such a type. -/
theorem lackingTy_candidate_binary (prog : Program) (formTy : Expr → CheckM (Option Ty)) (op : BinOp)
    (a b : Expr) :
    lackingTy.candidate prog formTy (.binary op a b) = (do
      unless op == .and || op == .or do
        return (lackingTy.lacking prog (← formTy (.binary op a b))).isSome
      if nestedTest b then
        unless ← lackingTy.candidate prog formTy a do return false
        lackingTy.candidate prog formTy b
      else
        unless ← lackingTy.candidate prog formTy b do return false
        lackingTy.candidate prog formTy a) := by
  rw [lackingTy.candidate]

theorem lackingTy_candidate_other (prog : Program) (formTy : Expr → CheckM (Option Ty)) (e : Expr)
    (notBinary : ∀ op a b, e ≠ .binary op a b) (notDrops : ∀ x pre early post, e ≠ .withDrops x pre early post) :
    lackingTy.candidate prog formTy e = (do pure (lackingTy.lacking prog (← formTy e)).isSome) := by
  cases e <;> first
    | exact absurd rfl (notBinary _ _ _) | exact absurd rfl (notDrops _ _ _ _)
    | (rw [lackingTy.candidate.eq_def]; done) | (rw [lackingTy.candidate.eq_def]; rfl)

end MojoGrimoire.Check
