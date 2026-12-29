import MojoGrimoire.Elab.Operations

/-!
Elaborating a tree of calls (#305). The slots of an origin argument
are needed before the call assigns drops, while the live slots that
its elaboration needs are known only after those drops are assigned.
Compute the first from the leaves upwards and save the second as a
function of the live slots. Each plan carries equalities to the ordinary
rules, which also justify using this plan for shallow
operations in `Quick.Expression`. Nested operations share the indexed
plan there.
-/

namespace MojoGrimoire.Elab
open MojoGrimoire.Core MojoGrimoire.Check

structure CallPlan (ctx : Ctx) (e : Expr) where
  slots : List Place
  run : Bool → List Place → Elaborated Expr
  slots_eq : slots = locSlots ctx.prog ctx.sl ctx.env e
  run_eq : ∀ top after, run top after = elabExpr ctx top e after

structure OperandPlan (ctx : Ctx) (es : List Expr) where
  origins : List Name → List Param → List Place
  direct : List Bool → List (List Place × Bool)
  run : List Place → List Place → List (List Place) → OperandOrder → List (Option (List Place)) →
    List Place → List Bool → Elaborated (List Expr)
  origins_eq : ∀ os ps, origins os ps = originArgs ctx.prog ctx.sl ctx.env os ps es
  direct_eq : ∀ ms, direct ms = directArgs ctx es ms
  run_eq : ∀ after held copies order backs live turns,
    run after held copies order backs live turns =
      elabOps ctx es after held copies order backs live turns

def OperandPlan.call {ctx : Ctx} {args : List Expr} (f : Name) (plan : OperandPlan ctx args) :
    CallPlan ctx (.call f args) :=
  { slots := match callSig ctx.prog f with
      | .ok sig => union (plan.origins sig.originNames sig.params)
          (givenPointed ctx.prog ctx.sl ctx.env sig (.call f args))
      | .error _ => []
    run := fun top after =>
      let backs := backReads ctx args (callParams ctx.prog f)
      let d := opDrops ctx.owned
        (plan.direct (callModes ctx.prog f) ++ mutHeld ctx args (callParams ctx.prog f))
        (union after (backUses backs))
      let gone := match callSig ctx.prog f with
        | .ok sig => transferredArgs ctx.sl false sig.params args
        | .error _ => []
      let pre := copiesFirst ctx (.call f args) args (diff d.1 gone)
      let copies := copyDrops ctx (.call f args) args pre
      let r := plan.run (union d.2.2 gone) [] copies (refFirst ctx (.call f args) args (operandOrder f)) (backLive [] backs) after
        (calledArgs ctx.prog f args)
      .opAt ctx (top && !writesBack ctx.prog args (callParams ctx.prog f)) (.call f args) (.call f r.out)
        r.uses (diff pre copies.flatten) (diff d.2.1 gone) r.dropped (union gone r.transferred)
    slots_eq := by simp only [plan.origins_eq, locSlots]; rfl
    run_eq := by intro top after; simp only [plan.direct_eq, plan.run_eq, elabExpr]; rfl }

def CallPlan.cons {ctx : Ctx} {e : Expr} {rest : List Expr} (p : CallPlan ctx e)
    (tail : OperandPlan ctx rest) : OperandPlan ctx (e :: rest) :=
  { origins := fun os ps => match ps with
      | [] => []
      | prm :: prms =>
        let next := tail.origins os prms
        if os.contains prm.name then
          union (match (generalizing := false) prm.conv, e with
            | .owned, .transfer q => ctx.sl.of q
            | .owned, _ => if isView prm.ty then p.slots else []
            | _, _ => p.slots) next
        else union ((openedBy ctx.prog ctx.sl ctx.env os prm e).flatMap fun q => ctx.sl.of q.place) next
    direct := fun ms =>
      let next := tail.direct ms.tail
      match (generalizing := false) e with
      | .call _ _ =>
        let m := ms.headD false
        (if lateValue ctx.prog e then ([], true)
          else (if m then ctx.owned.filter (p.slots.contains ·) else p.slots, m)) :: next
      | .temp _ (.list .int [inner]) =>
        directOf ctx inner true :: directOf ctx e (ms.headD false) :: next
      | _ =>
        (if lateValue ctx.prog e then ([], true) else directOf ctx e (ms.headD false)) :: next
    run := fun after held copies order backs callLive turns =>
      if ctx.standing then elabOps ctx (e :: rest) after held copies order backs callLive turns else
      let turn := turns.headD false
      let held' := if turn then held else if isGetter ctx.prog e then union held (placeUses ctx [e])
        else union held (literalReads ctx e)
      let last := if isGetter ctx.prog e then placeUses ctx [e] else literalReads ctx e
      let rs := tail.run after held' copies.tail (order.past last) backs.tail callLive turns.tail
      let after := order.live after
      let due := copies.headD []
      let r := if assigned order e rest then elabExpr (ctx.valueOf e) false e (union after held)
        else if turn then p.run false (union (union after held) rs.uses)
        else if isGetter ctx.prog e then
          let live := union after (union (getterKeeps ctx e) (lateUses ctx (readAfter ctx.prog order rest)))
          (backs.headD none).elim (elabLate ctx e live (union held rs.uses) due) fun back =>
            elabLate ctx e (union callLive back) (union (union held rs.uses) live) due
        else if wrapLiteral e || !due.isEmpty then
          elabLate ctx e (union after (argLoads ctx (readAfter ctx.prog order rest))) (union held rs.uses) due
        else p.run false (union (union after held) rs.uses)
      ⟨r.out :: rs.out, union (union r.uses (ctx.sl.passed e)) rs.uses, r.dropped ++ rs.dropped, union r.transferred rs.transferred⟩
    origins_eq := by intro os ps; cases ps <;> simp only [originArgs, p.slots_eq, tail.origins_eq] <;> rfl
    direct_eq := by
      intro ms
      simp only [tail.direct_eq, p.slots_eq]
      split
      · simp only [directArgs, directOf, locOperand]
        split <;> simp_all
      · simp [directArgs]
      · rw [directArgs]
        intro n i bad
        subst e
        rename_i _ h; exact h n i rfl
    run_eq := by
      intro after held copies order backs callLive turns
      cases h : ctx.standing
      · have ht : ∀ x, ctx.inTurn x = false := fun x => by simp [Ctx.inTurn, h]
        have hf : ∀ l : List Expr, l.filter (fun _ => true) = l := fun _ => List.filter_eq_self.2 (by simp)
        simp only [Bool.false_eq_true, ↓reduceIte, elabOps, p.run_eq, tail.run_eq, ht,
          Bool.not_false, hf, Ctx.plain_eq ctx h, Bool.false_or]
      · simp only [↓reduceIte] }

/-- Operators evaluate their operands in the original order. Carry the
plans of calls within them down to the actual evaluation of each one. -/
def CallPlan.binary {ctx : Ctx} {a b : Expr} (op : BinOp) (left : CallPlan ctx a)
    (right : CallPlan ctx b) : CallPlan ctx (.binary op a b) :=
  { slots := if givesView ctx.prog ctx.env (.binary op a b) then union left.slots right.slots else []
    run := fun top after =>
      if shortCircuit op a then ⟨.binary op a b, [], droppedIn (.binary op a b), []⟩
      else if op == .and || op == .or then
        let a₀ := if isGetter ctx.prog a then locOperand ctx a true else directOf ctx a true
        let rb := right.run false (union (union after (opKeep ctx b)) (literalReads ctx a))
        let d := opDrops ctx.owned [a₀, (rb.uses, false)] after
        let rest := diff (diff d.2.1 rb.dropped) rb.transferred
        let b' := if rest.isEmpty then rb.out else .withDrops (.withDrops rb.out [] [] []) [] [] rest
        let ra := left.run false d.2.2
        .op (.binary op ra.out b') (union ra.uses rb.uses) d.1 [] d.2.1
          (ra.dropped ++ (rest ++ rb.dropped)) (union ra.transferred rb.transferred)
      else
        let byVal := fun e => ((refSlots ctx.prog ctx.sl ctx.env e).2.bind (seqCompare op)).isNone
        let d := opDrops ctx.owned (comparedArgs ctx [a, b] [byVal a, byVal b]) after
        let late := lateValue ctx.prog
        let held := union (if isGetter ctx.prog a then placeUses ctx [a] else [])
          (literalReads ctx a)
        let rb := if late b then elabLate ctx b (union d.2.2 (firstLoadUses ctx a b)) held
          else if wrapLiteral b then elabLate ctx b (union d.2.2 (firstLoadUses ctx a b)) held
          else right.run false (union d.2.2 held)
        let ra := if late a then
            elabLate ctx a (union d.2.2 (if getterFirst ctx a b then [] else lateUses ctx [b])) rb.uses
          else if wrapLiteral a then elabLate ctx a (union d.2.2 (secondLoadUses ctx a b)) rb.uses
          else left.run false (union d.2.2 rb.uses)
        .opAt ctx top (.binary op a b) (.binary op ra.out rb.out) (union ra.uses rb.uses) d.1 d.2.1
          (ra.dropped ++ rb.dropped) (union ra.transferred rb.transferred)
    slots_eq := by simp only [locSlots, left.slots_eq, right.slots_eq]
    run_eq := by intro top after; simp only [elabExpr, left.run_eq, right.run_eq] }

def CallPlan.unary {ctx : Ctx} {a : Expr} (op : UnOp) (arg : CallPlan ctx a) :
    CallPlan ctx (.unary op a) :=
  { slots := []
    run := fun top after =>
      let d := opDrops ctx.owned (directArgs ctx [a] [true]) after
      let r := arg.run false d.2.2
      .opAt ctx top (.unary op a) (.unary op r.out) r.uses d.1 d.2.1 r.dropped r.transferred
    slots_eq := by simp [locSlots]
    run_eq := by intro top after; simp only [elabExpr, arg.run_eq] }

mutual
def planCall (ctx : Ctx) : (e : Expr) → CallPlan ctx e
  | .call f args => (planOperands ctx args).call f
  | .unary op a => .unary op (planCall ctx a)
  | .binary op a b => .binary op (planCall ctx a) (planCall ctx b)
  | e => ⟨locSlots ctx.prog ctx.sl ctx.env e, fun top => elabExpr ctx top e,
      rfl, fun _ _ => rfl⟩
def planOperands (ctx : Ctx) : (es : List Expr) → OperandPlan ctx es
  | [] => ⟨fun _ _ => [], fun _ => [], fun _ _ _ _ _ _ _ => ⟨[], [], [], []⟩,
      by intro _ ps; cases ps <;> simp [originArgs], by simp [directArgs], by simp [elabOps]⟩
  | e :: rest => (planCall ctx e).cons (planOperands ctx rest)
end

def elabPrepared (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) : Elaborated Expr :=
  match e with
  | .call .. | .binary .. | .unary .. => (planCall ctx e).run top after
  | _ => elabExpr ctx top e after

theorem elabExpr_eq_prepared : elabExpr = elabPrepared := by
  funext ctx top e after
  cases e <;> first | rfl | exact ((planCall ctx _).run_eq top after).symm

end MojoGrimoire.Elab
