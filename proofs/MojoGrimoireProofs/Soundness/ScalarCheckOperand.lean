import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarProgram
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Soundness.StructReadCheck
import MojoGrimoireProofs.Check.CallExprCases
import MojoGrimoireProofs.Check.OperandTypes

/-! Reading the operand forms of the fragment in the executable checker:
literals, variables, reads of fields and of list elements, calls of
functions and constructions, and operators. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

/-- A place of fields has no drops. -/
theorem placeDrops_fields {x : Name} : ∀ {p : Place} {steps : List Interp.Step},
    fieldSteps p = some (x, steps) → placeDrops p = []
  | .var _, _, _ => Check.placeDrops_var _
  | .field q f, _, path => by
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    rw [Check.placeDrops_field]
    exact placeDrops_fields hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- No argument of the fragment reads a getter late, so none has cleanup
until a getter is called. -/
theorem scalarGetterCleanup (prog : Program) {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    getterHasCleanup prog e = false := by
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨f, args, rfl, callee, -⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩
  · exact Check.getterHasCleanup_int prog _
  · exact Check.getterHasCleanup_bool prog _
  · exact Check.getterHasCleanup_place prog _
  · simp [Check.getterHasCleanup_call, lateGetter_field callee]
  · exact Check.getterHasCleanup_unary prog _ _
  · exact Check.getterHasCleanup_binary prog _ _ _

/-- No argument of a list of arguments of the fragment has cleanup until a
getter is called. -/
theorem scalarGettersCleanup (prog : Program) {P : List (Name × Ty)} :
    ∀ {es params}, opActuals prog P es params = true → gettersHaveCleanup prog es = false
  | [], _, _ => Check.gettersHaveCleanup_nil prog
  | e :: es, _, h => by
    obtain ⟨he | he, hes⟩ := opActuals_cons h
    · simp [Check.gettersHaveCleanup_cons, scalarGetterCleanup prog he, scalarGettersCleanup prog hes]
    · obtain ⟨_, _, _, _, rfl, -⟩ := forwardPlace_parts he
      simp [Check.gettersHaveCleanup_cons, Check.getterHasCleanup_place, scalarGettersCleanup prog hes]

mutual
/-- An argument of the fragment destroys nothing inside it. -/
theorem scalarExprDrops {prog : Program} {P : List (Name × Ty)} : ∀ {e : Expr}, opArg prog P e = true →
    exprDrops e = []
  | .place _, h => by
    rcases opArg_place h with ⟨x, steps, hs⟩ | ⟨x, i, rfl, hi⟩
    · simp [Check.exprDrops_place, placeDrops_fields hs]
    · simp [Check.exprDrops_place, Check.placeDrops_index, Check.placeDrops_var,
        scalarExprDrops (opArg_of_expr hi)]
  | .call f args, h => by simp [Check.exprDrops_call, scalarExprsDrops (opArg_call h).2.1]
  | .unary _ a, h => by
    simp [Check.exprDrops_unary, scalarExprDrops (opArg_of_expr (by simp only [opArg, opExpr, Bool.and_eq_true] at h; exact h.2))]
  | .binary _ a b, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    simp [Check.exprDrops_binary, scalarExprDrops (opArg_of_expr h.1), scalarExprDrops (opArg_of_expr h.2)]
  | .int _, _ => Check.exprDrops_int _
  | .bool _, _ => Check.exprDrops_bool _
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .num _, h | .funRef _, h | .callValue .., h => by simp [opArg, opExpr] at h

/-- The arguments of the fragment destroy nothing inside them. -/
theorem scalarExprsDrops {prog : Program} {P : List (Name × Ty)} : ∀ {es params},
    opActuals prog P es params = true → exprsDrops es = []
  | [], _, _ => Check.exprsDrops_nil
  | e :: es, _, h => by
    obtain ⟨he | he, hes⟩ := opActuals_cons h
    · simp [Check.exprsDrops_cons, scalarExprDrops he, scalarExprsDrops hes]
    · obtain ⟨_, _, _, _, rfl, root, -, typed⟩ := forwardPlace_parts he
      obtain ⟨_, hs⟩ := fieldSteps_of_root root typed
      simp [Check.exprsDrops_cons, Check.exprDrops_place, placeDrops_fields hs, scalarExprsDrops hes]
end

/-- Tracking the use of a getter or its assignment target does not change
the check of an argument of the fragment: no call in it reads a getter
late. -/
theorem scalarExprModes {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true)
    (ref late : Bool) (target : Option Place) (arg : Bool) :
    checkExprAs prog ref e late target arg = checkExprAs prog ref e := by
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨f, args, rfl, callee, -⟩ |
    ⟨_, _, rfl, _⟩ | ⟨op, a, b, rfl, ha, -⟩
  · rw [Check.checkExprAs_int, Check.checkExprAs_int]
  · rw [Check.checkExprAs_bool, Check.checkExprAs_bool]
  · rw [Check.checkExprAs_place, Check.checkExprAs_place]
  · exact Check.checkExprAs_call_modes prog ref args late target arg (opArg_ordinary h)
  · exact Check.checkExprAs_unary_modes prog ref _ _ late target arg
  · exact Check.checkExprAs_binary_modes prog ref op a b late target arg

/-- The type that the form of a call of an ordinary callee gives is the
result of its signature, unless a variable hides the callee. -/
theorem formTy_call (prog : Program) {f : Name} (args : List Expr) (h : OrdinaryCallee f) :
    operandTy.formTy prog false (.call f args) =
      (do
        if (← findVar f).isSome then pure none
        else settledResult prog (.call f args) (declaredResult prog f)) := by
  have no : ∀ g : Name, standardCall g = true → (f == g) = false := by
    intro g named
    cases eq : f == g with
    | false => rfl
    | true => rw [← eq_of_beq eq, h.standard] at named; cases named
  rw [operandTy.formTy.eq_def]
  simp only [builtinRange, builtinIteration, no "range" (by decide), no "iter" (by decide), no "next" (by decide),
    h.notLiteral, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false]

/-- Typing an argument of the fragment by its form reads the state. -/
theorem formTyReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} :
    ∀ {e : Expr}, opArg prog P e = true → CheckReads (operandTy.formTy prog false e) s (fun _ => True)
  | .int _, _ => by rw [Check.formTy_int]; exact CheckReads.pure _ trivial
  | .bool _, _ => by rw [Check.formTy_bool]; exact CheckReads.pure _ trivial
  | .place p, _ => by
    rw [Check.formTy_place]
    exact CheckReads.bind (placeTyReads prog s p) fun _ _ => CheckReads.pure _ trivial
  | .call f args, h => by
    rw [formTy_call prog args (opArg_ordinary h)]
    apply CheckReads.bind (findVarReads f s)
    intro _ _
    split
    · exact CheckReads.pure _ trivial
    · exact CheckReads.ofReadOnly (Check.settledResult_readonly _ _ _) s
  | .unary op a, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    rw [Check.formTy_unary]
    have operand := formTyReads (s := s) (opArg_of_expr h.2)
    cases op <;> first
      | exact CheckReads.pure _ trivial
      | exact CheckReads.bind operand fun _ _ => CheckReads.pure _ trivial
  | .binary op a b, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    rw [Check.formTy_binary]
    have left := formTyReads (s := s) (opArg_of_expr h.1)
    split
    · apply CheckReads.bind (formTyReads (opArg_of_expr h.2))
      intro t _
      split
      · exact CheckReads.pure _ trivial
      · exact CheckReads.bind left fun _ _ => CheckReads.pure _ trivial
    · split
      · exact CheckReads.bind left fun _ _ => CheckReads.pure _ trivial
      · exact CheckReads.pure _ trivial
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .num _, h | .funRef _, h | .callValue .., h => by simp [opArg, opExpr] at h

theorem operandTyReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {e : Expr}
    (h : opArg prog P e = true) :
    CheckReads (operandTy prog e) s (fun _ => True) :=
  catchAll (formTyReads h) (fun _ => CheckReads.pure _ trivial)

theorem scalarEmptyList {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    emptyList e = false := by
  cases e <;> first | rfl | simp [opArg, opExpr] at h

/-- The test of an operand by the `__bool__` of a struct that the program
does not declare checks nothing: a call `S.__bool__(e)` is an ordinary
call. -/
theorem testOperand_none {prog : Program} {s : Name} (none : findStruct prog s = .none) (e : Expr)
    (isLeft : Bool) (pass : Option (Ty × Check.State × Check.State)) :
    testOperand prog s e isLeft pass = pure () := by
  simp [testOperand, none]

/-- The struct whose `__bool__` an operand whose calls run no code of a
struct would test is not one of the program's. -/
theorem boolTest_free {prog : Program} {P : List (Name × Ty)} {e x : Expr} {s : Name}
    (free : opArg prog P e = true) (h : boolTest e = some (s, x)) : findStruct prog s = .none := by
  unfold boolTest at h
  split at h
  · rename_i f y
    split at h
    · rename_i hm
      cases h
      rcases (opArg_call free).1 with callee | cons
      · exact methodStruct_free callee hm
      · simp [calleeMethod_constructs cons] at hm
    · cases h
  · cases h

theorem scalarOperandFit {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true)
    (op : BinOp) (t : Option Ty) (left : Bool) :
    operandFit prog op e t left = pure none := by cases e <;> first | rfl | simp [opArg, opExpr] at h

theorem scalarHeldCopy {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    heldCopy prog e = pure false := by cases e <;> first | rfl | simp [opArg, opExpr] at h

theorem scalarHeldLeft {prog : Program} {P : List (Name × Ty)} {a b : Expr} (ha : opArg prog P a = true)
    (hb : opArg prog P b = true) (op : BinOp) (typeA typeB : CheckM Ty) :
    heldLeft prog op a b typeA typeB = pure none := by
  simp [heldLeft, conversionConstraint, convertedConstraint, Check.rejectMisfit, scalarHeldCopy ha,
    scalarHeldCopy hb]

theorem scalarKeepsBefore {prog : Program} {P : List (Name × Ty)} {a b : Expr} (ha : opArg prog P a = true)
    (hb : opArg prog P b = true) (op : BinOp) : keepsBefore prog op a b = pure false := by
  simp [keepsBefore, scalarHeldCopy ha, scalarHeldCopy hb]

theorem scalarBoolLhsMisfit {prog : Program} {P : List (Name × Ty)} {a : Expr} (ha : opArg prog P a = true)
    (op : BinOp) (b : Expr) : boolLhsMisfit prog op a b = pure none := by
  cases a <;> first | rfl | simp [opArg, opExpr] at ha

theorem scalarBoolRhsMisfit {prog : Program} {P : List (Name × Ty)} {b : Expr} (hb : opArg prog P b = true)
    (op : BinOp) (a : Expr) : boolRhsMisfit prog op a b = pure none := by
  cases b <;> first | rfl | simp [opArg, opExpr] at hb

/-- No argument of the fragment returns a reference. -/
theorem scalarReturnsRef {prog : Program} {P : List (Name × Ty)} (fragment : OpFunctions prog) {e : Expr}
    (h : opArg prog P e = true) : returnsRef prog e = pure false := by
  cases e with
  | call f args =>
    rw [Check.returnsRef_call]
    cases ok : callSig prog f with
    | error => rfl
    | ok sig => simp [Except.toOption, fragment.noOrigins f sig (opArg_ordinary h) (opArg_named h) ok]
  | int n => exact Check.returnsRef_int prog n
  | bool b => exact Check.returnsRef_bool prog b
  | place p => exact Check.returnsRef_place prog p
  | unary op a => exact Check.returnsRef_unary prog op a
  | binary op a b => exact Check.returnsRef_binary prog op a b
  | _ => simp [opArg, opExpr] at h

theorem scalarCopiedValue {prog : Program} {P : List (Name × Ty)} (fragment : OpFunctions prog) {e : Expr}
    (h : opArg prog P e = true) : ∃ copy : Bool, copiedValue prog e = pure copy := by
  cases e with
  | call f args =>
    refine ⟨false, ?_⟩
    have none : (callSig prog f).toOption.any (·.origin.isSome) = false := by
      cases ok : callSig prog f with
      | error => rfl
      | ok sig => simp [Except.toOption, fragment.noOrigins f sig (opArg_ordinary h) (opArg_named h) ok]
    rw [Check.copiedValue_call]
    simp only [none, ite_self]
    rfl
  | int n => exact ⟨_, Check.copiedValue_int prog n⟩
  | bool b => exact ⟨_, Check.copiedValue_bool prog b⟩
  | place p => exact ⟨_, Check.copiedValue_place prog p⟩
  | unary op a => exact ⟨_, Check.copiedValue_unary prog op a⟩
  | binary op a b => exact ⟨_, Check.copiedValue_binary prog op a b⟩
  | _ => simp [opArg, opExpr] at h

theorem candidateReads {prog : Program} {P : List (Name × Ty)} (s : Check.State) : ∀ {e : Expr},
    opArg prog P e = true → CheckReads (lackingTy.candidate prog (operandTy prog) e) s (fun _ => True)
  | .binary op a b, h => by
    have h' := h
    simp only [opArg, opExpr, Bool.and_eq_true] at h'
    rw [Check.lackingTy_candidate_binary]
    split
    · split
      · apply CheckReads.bind (candidateReads s (opArg_of_expr h'.1))
        intro r _; cases r
        · exact CheckReads.pure _ trivial
        · exact candidateReads s (opArg_of_expr h'.2)
      · apply CheckReads.bind (candidateReads s (opArg_of_expr h'.2))
        intro r _; cases r
        · exact CheckReads.pure _ trivial
        · exact candidateReads s (opArg_of_expr h'.1)
    · exact CheckReads.bind (operandTyReads h) (fun _ _ => CheckReads.pure _ trivial)
  | .int _, h | .bool _, h | .place _, h | .call .., h | .unary .., h => by
    rw [Check.lackingTy_candidate_other _ _ _ (fun _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e)]
    exact CheckReads.bind (operandTyReads h) (fun _ _ => CheckReads.pure _ trivial)
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .num _, h | .funRef _, h | .callValue .., h => by simp [opArg, opExpr] at h

theorem scalarLackingReads {prog : Program} {P : List (Name × Ty)} {e : Expr} (scalar : opArg prog P e = true)
    (s : Check.State) :
    CheckReads (lackingTy prog (operandTy prog) e) s (fun _ => True) := by
  unfold lackingTy
  apply CheckReads.bind (candidateReads s scalar)
  intro r _; cases r
  · exact CheckReads.pure _ trivial
  · exact CheckReads.bind (operandTyReads scalar) (fun _ _ => CheckReads.pure _ trivial)

theorem scalarBeforeMisfit {prog : Program} {P : List (Name × Ty)} {a b : Expr} (ha : opArg prog P a = true)
    (hb : opArg prog P b = true) (s : Check.State) (op : BinOp) :
    CheckReads (Before.operandMisfit prog op a b) s (fun _ => True) := by
  by_cases left : intLiteral a = true <;>
    by_cases logic : (op == .and || op == .or) = true <;>
    simp only [Before.operandMisfit, logic, ↓reduceIte, pure_bind] <;>
    repeat' first
      | exact CheckReads.pure _ trivial
      | apply CheckReads.bind (scalarLackingReads ha s); intro _ _
      | apply CheckReads.bind (scalarLackingReads hb s); intro _ _
      | apply CheckReads.bind (operandTyReads (prog := prog) ha); intro _ _
      | apply CheckReads.bind (operandTyReads (prog := prog) hb); intro _ _
      | split

theorem scalarOperandMisfit {prog : Program} {P : List (Name × Ty)} {a b : Expr} (ha : opArg prog P a = true)
    (hb : opArg prog P b = true) (s : Check.State) (op : BinOp) :
    CheckReads (operandMisfit prog op a b) s (fun _ => True) := by
  unfold operandMisfit
  simp only [scalarKeepsBefore ha hb, pure_bind]
  split
  · exact scalarBeforeMisfit ha hb s op
  · simp only [scalarOperandFit ha, scalarOperandFit hb, pure_bind]
    repeat' first
      | exact CheckReads.pure _ trivial
      | apply CheckReads.bind (operandTyReads (prog := prog) ha); intro _ _
      | apply CheckReads.bind (operandTyReads (prog := prog) hb); intro _ _
      | split

theorem scalarLeftLacks {prog : Program} {P : List (Name × Ty)} {a : Expr} (ha : opArg prog P a = true)
    (s : Check.State) (op : BinOp) :
    CheckReads (leftLacks prog op a) s (fun _ => True) := by
  unfold leftLacks
  split
  · split
    · exact CheckReads.pure _ trivial
    · exact CheckReads.bind (scalarLackingReads ha s) (fun _ _ => CheckReads.pure _ trivial)
  · exact CheckReads.pure _ trivial

theorem scalarByRef {prog : Program} {P : List (Name × Ty)} {a b : Expr} (ha : opArg prog P a = true)
    (hb : opArg prog P b = true) (s : Check.State) (op : BinOp) (left : Bool) :
    CheckReads (byRef prog op a b left) s (fun _ => True) := by
  unfold byRef
  simp only [scalarKeepsBefore ha hb, scalarKeepsBefore hb ha, ite_self, pure_bind, Bool.false_eq_true,
    ↓reduceIte]
  split
  · exact CheckReads.pure _ trivial
  · apply CheckReads.bind (operandTyReads ha)
    intro t _
    simp only [scalarOperandFit hb, pure_bind]
    split <;> exact CheckReads.pure _ trivial

theorem scalarReadsSelf {prog : Program} {P : List (Name × Ty)} {a : Expr} (ha : opArg prog P a = true)
    (s : Check.State) (op : BinOp) :
    CheckReads (readsSelf prog op a) s (fun _ => True) := by
  unfold readsSelf
  split
  · exact CheckReads.bind (operandTyReads ha) (fun _ _ => CheckReads.pure _ trivial)
  · exact CheckReads.pure _ trivial

end ScalarCheck
end MojoGrimoire.Soundness
