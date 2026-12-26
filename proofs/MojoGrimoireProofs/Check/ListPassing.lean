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

/-- A direct list variable passed by reference, or one of its elements
passed mutably. The variable is not an alias bound with `ref`. -/
inductive ListBorrow (vars : List VarState) (x : Name) : Expr × Param → Prop where
  | root {v : VarState} {u : Ty} {n : Name} {c : Conv}
      (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
      (plain : ∀ os ss m tmp, v.access ≠ .alias os ss m tmp)
      (mode : c = .read ∨ c = .mutable) (view : isView (.list u) = false) (noPtr : holdsPointer u = false) :
      ListBorrow vars x (.place (.var x), ⟨c, n, .list u⟩)
  | element {v : VarState} {u : Ty} {n : Name} {i : Expr}
      (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
      (plain : ∀ os ss m tmp, v.access ≠ .alias os ss m tmp) (view : isView u = false)
      (noPtr : holdsPointer u = false) :
      ListBorrow vars x (.place (.index (.var x) i), ⟨.mutable, n, u⟩)

/-- The subscript is into a list, even when its element has type `Int`.
It is passed by location to a mutable parameter. -/
theorem locationArgs_mutListElement {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (n : Name) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (plain : ∀ os ss m tmp, v.access ≠ .alias os ss m tmp) (view : isView u = false)
    (own : (n == joinedParam) = false) (noPtr : holdsPointer u = false) :
    let p : Place := .index (.var x) i
    (locationArgs prog [⟨.mutable, n, u⟩] [.place p]).run s =
      .ok ([{ conv := .mutable, place := p, places := [p], shapes := [some (x, [.listElem])], param := n }], s) := by
  have typed : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  have int : (intElem prog (.index (.var x) i)).run s = .ok (some false, s) := by
    unfold intElem
    change Except.tryCatch ((placeTy prog (.var x) >>= fun t => pure (some (computedElement t))).run s) _ = _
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
  exact locationArgs_direct (passedByValue_mutable prog rfl) view own noPtr
    (resolvePlace_local (p := .index (.var x) i) found plain)
    (throughPart_local (p := .index (.var x) i) found plain) noBit shape

/-- A borrow contributes a single location, either the whole variable
or a single list step. Neither is lent to a `ref` parameter. -/
theorem ListBorrow.location {s : State} {x : Name} {a : Expr × Param} (borrow : ListBorrow s.vars x a)
    (own : (a.2.name == joinedParam) = false) (prog : Program) :
    ∃ p path, a.1 = .place p ∧ caseHolder? p = none ∧ (path = [] ∨ path = [.listElem]) ∧
      (a.2.conv = .read ∨ a.2.conv = .mutable) ∧
      (locationArgs prog [a.2] [a.1]).run s =
        .ok ([{ conv := a.2.conv, place := p, places := [p], shapes := [some (x, path)], param := a.2.name }], s) := by
  cases borrow with
  | @root v u n c found _ plain mode view noPtr =>
    refine ⟨.var x, [], rfl, rfl, .inl rfl, mode, ?_⟩
    have value : passedByValue prog ⟨c, n, .list u⟩ = false := by rcases mode with rfl | rfl <;> rfl
    exact locationArgs_direct (prm := ⟨c, n, .list u⟩) value view own noPtr
      (resolvePlace_local (p := .var x) (by rw [splitPlace_var]; exact found) plain)
      (throughPart_local (p := .var x) (by rw [splitPlace_var]; exact found) plain) rfl rfl
  | @element v u n i found list plain view noPtr =>
    exact ⟨_, _, rfl, rfl, .inr rfl, .inr rfl, locationArgs_mutListElement i n found list plain view own noPtr⟩

/-- A mutable list or element cannot share a root with any other
location of the whole list or of an element, at any index, unless a closure captured it. -/
theorem checkExclusive_list {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post)
    (mutable : l.conv = .mutable) (own : l.captured = false)
    {a b : Place} {x : Name} {p q : List ShapeStep}
    (left : (a, some (x, p)) ∈ l.located) (right : (b, some (x, q)) ∈ o.located)
    (whole : caseHolder? a = none) (first : p = [] ∨ p = [.listElem]) (second : q = [] ∨ q = [.listElem]) : False := by
  refine checkExclusive_direct ok split other mutable own left right (.inl whole) ?_
  rcases first with rfl | rfl <;> rcases second with rfl | rfl <;> decide

end MojoGrimoire.Check
