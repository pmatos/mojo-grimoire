import MojoGrimoire.Elab.Operations

/-!
What elaboration of the operations of an expression
(`MojoGrimoire.Elab.Operations`) returns with each elaborated expression is
what walking the expression would give: the slots it uses and those that
the elaborated expression destroys.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- An operation's drops come before those of its operands. -/
theorem droppedIn_withDropsOf (e : Expr) (pre early post : List Place) :
    droppedIn (withDropsOf e pre early post) = pre ++ early ++ post ++ droppedIn e := by
  unfold withDropsOf
  split <;> simp_all [droppedIn]

mutual
/-- Elaboration finds the slots that an expression uses. -/
theorem elabExpr_uses (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    (elabExpr ctx top e after).uses = uses ctx.sl e := by
  match e with
  | .call _ args | .method _ _ args | .listInit _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .binary op a b =>
    simp only [elabExpr]
    split <;> (try split) <;> (try split) <;>
      simp [Elaborated.op, Elaborated.opAt, uses, elabExpr_uses, elabLate_uses]
  | .unary op a => simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabExpr_uses]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .copy p => simp [elabExpr, Elaborated.op, Elaborated.opAt]
  | .temp x v => simp [elabExpr, uses, elabExpr_uses]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .withDrops .. => simp [elabExpr, droppedIn]
termination_by structural e

/-- Elaboration finds the slots that operands use. -/
theorem elabOps_uses (ctx : Ctx) (es : List Expr) (after held : List Place) :
    (elabOps ctx es after held).uses = usesList ctx.sl es := by
  match es with
  | [] => simp [elabOps, usesList]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> simp [usesList, elabExpr_uses, elabLate_uses, elabOps_uses]
termination_by structural es

/-- Elaboration finds the slots that an operand read late, a subscript or
a literal, uses. -/
theorem elabLate_uses (ctx : Ctx) (e : Expr) (after held : List Place) :
    (elabLate ctx e after held).uses = uses ctx.sl e := by
  match e with
  | .call f args => simp [elabLate, Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .temp .. =>
    simp [elabLate]
termination_by structural e
end

mutual
/-- Elaboration finds the slots that the elaborated expression destroys. -/
theorem elabExpr_dropped (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    (elabExpr ctx top e after).dropped = droppedIn (elabExpr ctx top e after).out := by
  match e with
  | .call _ args | .method _ _ args | .listInit _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .binary op a b =>
    simp only [elabExpr]
    split
    · split <;> split <;> simp_all [Elaborated.op, droppedIn_withDropsOf, droppedIn, elabExpr_dropped]
    · split <;> split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn,
        elabExpr_dropped, elabLate_dropped]
  | .unary op a =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabExpr_dropped]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .copy p => simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn]
  | .temp x v => simp [elabExpr, droppedIn, elabExpr_dropped]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .withDrops .. => simp [elabExpr, droppedIn]
termination_by structural e

/-- Elaboration finds the slots that the elaborated operands destroy. -/
theorem elabOps_dropped (ctx : Ctx) (es : List Expr) (after held : List Place) :
    (elabOps ctx es after held).dropped = droppedList (elabOps ctx es after held).out := by
  match es with
  | [] => simp [elabOps, droppedList]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> simp [droppedList, elabExpr_dropped, elabLate_dropped, elabOps_dropped]
termination_by structural es

/-- Elaboration finds the slots that the elaborated operand read late, a
subscript or a literal, destroys. -/
theorem elabLate_dropped (ctx : Ctx) (e : Expr) (after held : List Place) :
    (elabLate ctx e after held).dropped = droppedIn (elabLate ctx e after held).out := by
  match e with
  | .call f args =>
    simp [elabLate, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .temp .. =>
    simp [elabLate]
termination_by structural e
end

end MojoGrimoire.Elab
