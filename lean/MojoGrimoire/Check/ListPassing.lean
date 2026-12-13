import MojoGrimoire.Check.FieldPassing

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

/-- A direct list variable passed by reference, or one of its elements
passed mutably. The variable is not an alias bound with `ref`. -/
inductive ListBorrow (vars : List VarState) (x : Name) : Expr × Param → Prop where
  | root {v : VarState} {u : Ty} {n : Name} {c : Conv}
      (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
      (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
      (mode : c = .read ∨ c = .mutable) :
      ListBorrow vars x (.place (.var x), ⟨c, n, .list u⟩)
  | element {v : VarState} {u : Ty} {n : Name} {i : Expr}
      (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
      (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp) :
      ListBorrow vars x (.place (.index (.var x) i), ⟨.mutable, n, u⟩)

/-- The subscript is into a list, even when its element has type `Int`.
It is passed by location to a mutable parameter. -/
theorem locationArgs_mutListElement {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (n : Name) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp) :
    let p : Place := .index (.var x) i
    (locationArgs prog [⟨.mutable, n, u⟩] [.place p]).run s =
      .ok ([{ conv := .mutable, place := p, places := [p], shapes := [some (x, [.listElem])] }], s) := by
  have typed : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  have int : (intElem prog (.index (.var x) i)).run s = .ok (some false, s) := by
    unfold intElem
    change Except.tryCatch ((placeTy prog (.var x) >>= fun t => pure (some (t == .int))).run s) _ = _
    rw [StateT.run_bind, typed]
    rfl
  have shape : (placeShape prog (.index (.var x) i)).run s = .ok (some (x, [.listElem]), s) := by
    rw [placeShape_eq]
    change Except.tryCatch ((shapeOf prog (.index (.var x) i) >>= fun t => pure (some t)).run s) _ = _
    rw [StateT.run_bind, shapeOf_listElement i found list]
    rfl
  have noBit : (intElemBool prog (.index (.var x) i)).run s = .ok (false, s) := by
    rw [intElemBool, bind_value int]
    rfl
  exact locationArgs_direct (.inr rfl) (passedByValue_mutable prog rfl)
    (resolvePlace_local (p := .index (.var x) i) found plain) noBit shape

/-- A borrow contributes a single location, either the whole variable
or a single list step. Neither is lent to a `ref` parameter. -/
theorem ListBorrow.location {s : State} {x : Name} {a : Expr × Param} (borrow : ListBorrow s.vars x a)
    (prog : Program) :
    ∃ p path, a.1 = .place p ∧ (path = [] ∨ path = [.listElem]) ∧
      (a.2.conv = .read ∨ a.2.conv = .mutable) ∧
      (locationArgs prog [a.2] [a.1]).run s =
        .ok ([{ conv := a.2.conv, place := p, places := [p], shapes := [some (x, path)] }], s) := by
  cases borrow with
  | @root v u n c found _ plain mode =>
    have direct : ¬ v.access matches .alias .. := by
      cases h : v.access <;> simp
      exact plain _ _ _ _ h
    have passed := RefFacts.passedPlace_plainVar prog c found direct
    refine ⟨.var x, [], rfl, .inl rfl, mode, ?_⟩
    have value : passedByValue prog ⟨c, n, .list u⟩ = false := by rcases mode with rfl | rfl <;> rfl
    rw [locationArgs_cons, locationArgs_nil, pure_bind]
    rcases mode with rfl | rfl
    all_goals
      simp only [value, intElemBool_var, pure_bind, Bool.and_false, Bool.false_eq_true, ite_false]
      rw [bind_value passed]
      rfl
  | @element v u n i found list plain =>
    exact ⟨_, _, rfl, .inr rfl, .inr rfl, locationArgs_mutListElement i n found list plain⟩

/-- A mutable list or element cannot share a root with any other
location of the whole list or of an element, at any index. -/
theorem checkExclusive_list {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post)
    (mutable : l.conv = .mutable) (direct : l.lent = false)
    {a b : Place} {x : Name} {p q : List ShapeStep}
    (left : (a, some (x, p)) ∈ l.located) (right : (b, some (x, q)) ∈ o.located)
    (first : p = [] ∨ p = [.listElem]) (second : q = [] ∨ q = [.listElem]) : False := by
  refine checkExclusive_direct ok split other mutable direct left right ?_
  rcases first with rfl | rfl <;> rcases second with rfl | rfl <;> decide

/-- Among the arguments of a call that passes exclusivity, two borrows
of the same list variable must both be reads. The checks of the
arguments between locating them and checking exclusivity may change
the state. -/
theorem listArgumentsApart {prog : Program} {s mid checked out : State} {ps : List Param}
    {args : List Expr} {locs : List PassedLoc}
    (located : (locationArgs prog ps args).run s = .ok (locs, mid))
    (ok : (checkExclusive locs).run checked = .ok ((), out)) :
    (args.zip ps).Pairwise fun a b => ∀ x, ListBorrow s.vars x a → ListBorrow s.vars x b →
      a.2.conv = .read ∧ b.2.conv = .read := by
  apply List.pairwise_of_forall_sublist
  intro a b sub x first second
  obtain ⟨p, path, -, shape, mode, left⟩ := first.location prog
  obtain ⟨q, path', -, shape', mode', right⟩ := second.location prog
  refine directArguments_read located ok sub mode mode' left right ?_
  rcases shape with rfl | rfl <;> rcases shape' with rfl | rfl <;> decide

/-- A successful call with a resolved signature checks its arguments
from the original state and satisfies list exclusivity there. -/
theorem checkExprAs_listArguments {prog : Program} {s out : State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out)) :
    (∃ fit ks mid, (checkArgs prog fit f .call sig.params args sig.params.length args.length).run s =
      .ok (ks, mid)) ∧
    (args.zip sig.params).Pairwise fun a b => ∀ x, ListBorrow s.vars x a → ListBorrow s.vars x b →
      a.2.conv = .read ∧ b.2.conv = .read := by
  obtain ⟨_, _, _, _, located, check, exclusive⟩ := checkExprAs_arguments callee ok
  exact ⟨⟨_, _, _, check⟩, listArgumentsApart located exclusive⟩

/-- A call expression with a signature that validates successfully
satisfies list exclusivity for the variables in scope at entry. -/
theorem checkExprAs_listArgumentsApart {prog : Program} {s out : State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out)) :
    (args.zip sig.params).Pairwise fun a b => ∀ x, ListBorrow s.vars x a → ListBorrow s.vars x b →
      a.2.conv = .read ∧ b.2.conv = .read :=
  (checkExprAs_listArguments callee ok).2

/-- A list literal for a read-only list parameter is matched after
checking its elements as owned operands and rechecking their reads.
The literal itself contributes no borrowed place. -/
theorem checkArg_readListLiteral (prog : Program) (callee name : Name) (t : Ty) {u : Ty} {es : List Expr}
    (elem : u = .int ∨ u = .bool) (clean : gettersHaveCleanup prog es = false) :
    SameOk (checkArg prog .call callee ⟨.read, name, .list t⟩ .call (.list (.list u) es)) (do
      let ls ← checkArgs prog .call (typeName (.list u)) .operand
        (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length
      recheckLocs prog (literalElemLocs es ls)
      expectArg .call (.list t) (.list u)
      pure ([], ← mark)) := by
  have visible : rejectTypeName prog (.list u) = pure () := by rcases elem with rfl | rfl <;> rfl
  have scalar : literalElem prog .call (.list u) es.length = pure u := by rcases elem with rfl | rfl <;> rfl
  have read : passValue .call callee .read = pure () := by rfl
  rw [checkArg.eq_def]
  apply SameOk.trans (deferList?_agrees _ _ _ _)
  simp [visible, read, scalar, loadLiteral, finishGetterLoads_clean prog _ _ clean,
    expectLiteralArg_notBool .call callee (t := .list t) (by simp), nestedLocs]
  exact SameOk.refl _

end MojoGrimoire.Check
