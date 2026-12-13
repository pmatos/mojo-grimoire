import MojoGrimoire.Check.ArgOrderFacts
import MojoGrimoire.Check.KeepReads
import MojoGrimoire.Check.ListElementWrite
import MojoGrimoire.Check.RefPassing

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
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  have find : (findVar x).run s = .ok (some v, s) := by rw [findVar_run, found]
  have direct := resolvePlace_local (p := .index (.var x) i) found plain
  dsimp only
  rw [locationArgs_cons, locationArgs_nil, pure_bind]
  simp only [passedByValue_mutable prog (prm := ⟨.mutable, n, u⟩) rfl, Bool.false_eq_true, ite_false,
    intElemBool, bind_assoc, bind_value int, pure_bind]
  rw [ite_eq_right (by decide), passedPlace_eq, bind_assoc, bind_value get, direct]
  simp only [List.mapM_cons, List.mapM_nil, subscriptsMutable_eq, throughTransfer,
    Bool.false_eq_true, ite_false, mayChange_eq, bind_assoc, splitPlace]
  rw [bind_value shape]
  simp only [pure_bind]
  rw [bind_value find]
  rfl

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

/-- Locating the arguments of a call adds each argument's locations
before those of the remaining arguments. -/
theorem locationArgs_prepend (prog : Program) (prm : Param) (ps : List Param) (a : Expr) (args : List Expr) :
    locationArgs prog (prm :: ps) (a :: args) = (do
      let rest ← locationArgs prog ps args
      let first ← locationArgs prog [prm] [a]
      pure (first ++ rest)) := by
  rw [locationArgs_cons, locationArgs_cons, locationArgs_nil, pure_bind]
  congr 1
  funext rest
  split
  · simp
  split
  · simp
  split
  · simp only [bind_assoc]
    congr 1
    funext b
    split <;> simp
  simp only [bind_assoc]
  congr 1
  funext r
  split <;> simp

/-- Select any arguments in order, each contributing one location when
taken alone. Those locations occur in that order in the full call. -/
theorem locationArgs_selected {prog : Program} {s out : State} {ps : List Param} {args : List Expr}
    {locs : List PassedLoc} (run : (locationArgs prog ps args).run s = .ok (locs, out))
    (selected : List ((Expr × Param) × PassedLoc))
    (sub : (selected.map Prod.fst).Sublist (args.zip ps))
    (each : ∀ a l, (a, l) ∈ selected →
      (locationArgs prog [a.2] [a.1]).run s = .ok ([l], s)) :
    (selected.map Prod.snd).Sublist locs := by
  induction ps generalizing args locs out selected with
  | nil =>
    simp at sub
    simp [sub]
  | cons prm ps ih =>
    cases args with
    | nil =>
      simp at sub
      simp [sub]
    | cons a args =>
      rw [locationArgs_prepend] at run
      obtain ⟨rest, mid, tail, run⟩ := bind_success run
      have same : mid = s := Untouched.locationArgs_readonly prog ps args s mid rest tail
      subst mid
      obtain ⟨first, last, head, done⟩ := bind_success run
      change Except.ok (ε := CheckError) (first ++ rest, last) = .ok (locs, out) at done
      cases done
      rw [List.zip_cons_cons, List.sublist_cons_iff] at sub
      rcases sub with skip | ⟨_, eq, sub⟩
      · exact List.sublist_append_of_sublist_right (ih tail selected skip each)
      cases selected with
      | nil => simp
      | cons pair more =>
        obtain ⟨arg, l⟩ := pair
        simp only [List.map_cons, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        rw [each _ _ (.head _)] at head
        cases head
        exact (ih tail more sub (fun b o h => each b o (.tail _ h))).cons_cons _

/-- A mutable list or element cannot share a root with any other
location of the whole list or of an element, at any index. -/
theorem checkExclusive_list {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post)
    (mutable : l.conv = .mutable) (direct : l.lent = false)
    {a b : Place} {x : Name} {p q : List ShapeStep}
    (left : (a, some (x, p)) ∈ l.located) (right : (b, some (x, q)) ∈ o.located)
    (first : p = [] ∨ p = [.listElem]) (second : q = [] ∨ q = [.listElem]) : False := by
  have apart := RefFacts.checkExclusive_apart ok split other mutable _ left _ right
  rcases first with rfl | rfl <;> rcases second with rfl | rfl <;>
    simp [clashes, shapesOverlap, direct] at apart
  cases apart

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
  let l : PassedLoc := { conv := a.2.conv, place := p, places := [p], shapes := [some (x, path)] }
  let o : PassedLoc := { conv := b.2.conv, place := q, places := [q], shapes := [some (x, path')] }
  have here : (p, some (x, path)) ∈ l.located := .head _
  have there : (q, some (x, path')) ∈ o.located := .head _
  have pair : [l, o].Sublist locs := by
    refine locationArgs_selected located [(a, l), (b, o)] sub ?_
    intro arg loc mem
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left
    · exact right
  obtain ⟨before, after, split, inL, rest⟩ := List.cons_sublist_iff.mp pair
  obtain ⟨pre, mid, pos⟩ := List.append_of_mem inL
  obtain ⟨post, tail, pos'⟩ := List.append_of_mem (List.mem_of_cons_sublist rest)
  constructor
  · refine mode.resolve_right fun mutable => ?_
    have atL : locs = pre ++ l :: (mid ++ after) := by
      rw [split, pos, List.append_assoc, List.cons_append]
    exact checkExclusive_list ok atL
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_cons_sublist rest)))
      mutable rfl here there shape shape'
  · refine mode'.resolve_right fun mutable => ?_
    have atO : locs = (before ++ post) ++ o :: tail := by rw [split, pos', List.append_assoc]
    exact checkExclusive_list ok atO (List.mem_append_left _ (List.mem_append_left _ inL))
      mutable rfl there here shape' shape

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
  have after {act : CheckM Unit} {next : Unit → CheckM Ty}
      (run : (act >>= next).run s = .ok (t, out)) (reads : ReadOnly act) :
      (next ()).run s = .ok (t, out) := by
    obtain ⟨_, mid, first, rest⟩ := bind_success run
    have same : mid = s := reads s mid () first
    exact same ▸ rest
  rw [checkExprAs_call] at ok
  dsimp only at ok
  split at ok
  all_goals replace ok := after ok (resolve_callee_state _ _ _)
  case' h_1 => replace ok := after ok (type_first_state _ _ _ _)
  all_goals
    replace ok := after ok (Untouched.requireInPlace_readonly _ _)
    replace ok := after ok (reject_called_state _ _ _)
    rw [callee] at ok
    obtain ⟨locs, mid, located, ok⟩ := bind_success ok
    have same : mid = s := Untouched.locationArgs_readonly prog sig.params _ s mid locs located
    subst mid
    obtain ⟨_, _, atGet, ok⟩ := bind_success ok
    change Except.ok (ε := CheckError) (s, s) = _ at atGet
    cases atGet
    obtain ⟨_, _, ordered, _⟩ := bind_success ok
    refine ⟨⟨_, _, _, order_ok _ _ _ _ _ _ _ ordered⟩, ?_⟩
    rw [callOrder_eq] at ordered
    obtain ⟨_, _, _, ordered⟩ := bind_success ordered
    obtain ⟨_, _, _, ordered⟩ := bind_success ordered
    obtain ⟨_, _, exclusive, _⟩ := bind_success ordered
    exact listArgumentsApart located exclusive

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
  simp [visible, read, scalar, finishGetterLoads_clean prog .source _ clean,
    expectLiteralArg_notBool .call callee (t := .list t) (by simp), nestedLocs]
  exact SameOk.refl _

end MojoGrimoire.Check
