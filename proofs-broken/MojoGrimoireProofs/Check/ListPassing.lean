import MojoGrimoireProofs.Check.FieldPassing

/-!
The exclusivity premise for binding borrowed list arguments in step 4
of #36. The call frame needs to know that two arguments borrowing the
same list variable can only be two reads. This includes passing an
element mutably (D-0017), even across unrelated arguments and in either
order. A copied scalar element is no borrow. These facts concern the
locations of a call, independently of the evaluation of its arguments.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup RootCleanup

/-- Among the arguments of a call that passes exclusivity, two borrows
of the same list variable must both be reads. The checks of the
arguments between locating them and checking exclusivity may change
the state. -/
theorem listArgumentsApart {prog : Program} {s mid checked out : State} {ps : List Param}
    {args : List Expr} {locs : List PassedLoc} (plain : ∀ p ∈ ps, holdsPointer p.ty = false)
    (located : (locationArgs prog ps args).run s = .ok (locs, mid))
    (ok : (checkExclusive locs).run checked = .ok ((), out)) :
    (args.zip ps).Pairwise fun a b => ∀ x, ListBorrow s.vars x a → ListBorrow s.vars x b →
      a.2.conv = .read ∧ b.2.conv = .read := by
  apply List.pairwise_of_forall_sublist
  intro a b ss x first second
  obtain ⟨p, path, -, whole, shape, mode, left⟩ := first.location prog
  obtain ⟨q, path', -, -, shape', mode', right⟩ := second.location prog
  refine directArguments_read plain located ok ss mode mode' left right whole ?_
  rcases shape with rfl | rfl <;> rcases shape' with rfl | rfl <;> decide

/-- A successful call with a resolved signature checks its arguments
from the original state and satisfies list exclusivity there. -/
theorem checkExprAs_listArguments {prog : Program} {s out : State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    (ordinary : OrdinaryCallee f) (callee : callSig prog f = .ok sig) (result : holdsPointer sig.result = false)
    (plain : ∀ p ∈ sig.params, holdsPointer p.ty = false)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out)) :
    (∃ fit ks mid, (checkArgs prog fit f .call sig.params args sig.params.length args.length).run
      { s with slotted := true, slotFrom := s.deferred.size } = .ok (ks, mid)) ∧
    (args.zip sig.params).Pairwise fun a b => ∀ x, ListBorrow s.vars x a → ListBorrow s.vars x b →
      a.2.conv = .read ∧ b.2.conv = .read := by
  obtain ⟨_, _, _, _, located, check, exclusive⟩ := checkExprAs_arguments ordinary callee result plain ok
  exact ⟨⟨_, _, _, check⟩, listArgumentsApart plain located exclusive⟩

/-- A call expression with a signature that validates successfully
satisfies list exclusivity for the variables in scope at entry. -/
theorem checkExprAs_listArgumentsApart {prog : Program} {s out : State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    (ordinary : OrdinaryCallee f) (callee : callSig prog f = .ok sig) (result : holdsPointer sig.result = false)
    (plain : ∀ p ∈ sig.params, holdsPointer p.ty = false)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out)) :
    (args.zip sig.params).Pairwise fun a b => ∀ x, ListBorrow s.vars x a → ListBorrow s.vars x b →
      a.2.conv = .read ∧ b.2.conv = .read :=
  (checkExprAs_listArguments ordinary callee result plain ok).2

/-- A list literal for a read-only list parameter is matched after
checking its elements as owned operands and rechecking their reads.
The literal itself contributes no borrowed place. -/
theorem checkArg_readListLiteral (prog : Program) {callee : Name} (ordinary : OrdinaryCallee callee) (name : Name)
    (t : Ty) {u : Ty} {es : List Expr} (elem : u = .int ∨ u = .bool) :
    SameOk (checkArg prog .call callee ⟨.read, name, .list t⟩ .call (.list (.list u) es)) (do
      let stands ← literalStands callee .call
      withStanding stands do
        buildArg prog es (.list u) (← checkArgs prog .call (typeName (.list u)) .operand
          (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length)
      expectArg .call (.list t) (.list u)
      pure ([], ← mark)) := by
  have visible : rejectTypeName prog (.list u) = pure () := by rcases elem with rfl | rfl <;> rfl
  have scalar : literalElem prog .call (.list u) es.length = pure u := by rcases elem with rfl | rfl <;> rfl
  have read : passValue .call callee .read = pure () := by rfl
  have turn : argTurn prog callee (some ⟨.read, name, .list t⟩) (.list (.list u) es) = .late := by
    simp [argTurn, takenInTurn, ordinary.notSetter, ordinary.notLate prog]
  have shared : checkSharedAccess u es = pure () := by rcases elem with rfl | rfl <;> rfl
  have last : (ArgTurn.late != ArgTurn.late) = false := rfl
  rw [checkArg.eq_def]
  apply SameOk.trans (deferList?_agrees _ _ _ _)
  simp [turnLiteral, turn, shared, last, visible, read, scalar,
    expectLiteralArg_notBool .call callee (t := .list t) (by simp), nestedLocs]
  exact SameOk.refl _

end MojoGrimoire.Check
