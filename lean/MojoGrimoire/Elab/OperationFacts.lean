import MojoGrimoire.Elab.Operations

/-!
What elaboration of the operations of an expression
(`MojoGrimoire.Elab.Operations`) returns with each elaborated expression or
place is what walking the input would give: here the slots it uses and
those that the elaborated expression or place destroys, and in
`MojoGrimoire.Elab.OperationTransfers` those that it transfers from.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- A slot is in a union when it is in either list. -/
theorem mem_union_iff {s : Place} {a b : List Place} :
    s ∈ union a b ↔ s ∈ a ∨ s ∈ b := by
  by_cases h : s ∈ a <;> simp [union, h]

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
  | .call _ args | .listInit _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .method p _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabOps_uses,
      elabPlaceSum_uses _ p]
  | .binary op a b =>
    cases h : shortCircuit op a
    case true => simp [elabExpr, uses, h]
    simp only [elabExpr, h, Bool.false_eq_true, ↓reduceIte]
    (repeat' split) <;>
      simp [Elaborated.op, Elaborated.opAt, uses, h, elabExpr_uses, elabLate_uses]
  | .unary op a => simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabExpr_uses]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .copy p | .place p | .transfer p =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, uses, elabPlaceSum_uses _ p]
  | .callValue t c args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, uses,
      elabOps_uses, elabExpr_uses]
  | .temp x v => simp [elabExpr, uses, elabExpr_uses]
  | .withDrops w .. => simp [elabExpr, uses, elabWrapped_uses]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [elabExpr]
termination_by structural e

/-- Elaboration finds the slots that an operand wrapped with drops, the
element of an `Int` read late among them, uses. -/
theorem elabWrapped_uses (ctx : Ctx) (w : Expr) (pre early post after held due : List Place) :
    (elabWrapped ctx w pre early post after held due).uses = uses ctx.sl w := by
  match w with
  | .place (.index q i) =>
    by_cases hg : isGetter ctx.prog i <;>
      simp [elabWrapped, elemOut, hg, uses, indexUses, Slots.named, Slots.looksAt, looksAtAny, elabLate_uses, elabExpr_uses, elabPlaceSum_uses]
  | .place (.var _) | .place (.deref ..) | .place (.field ..) | .place (.transferred _) | .int _ | .num _
    | .bool _ | .str _ | .transfer _ | .copy _ | .call .. | .method .. | .unary .. | .binary ..
    | .list .. | .listInit .. | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp [elabWrapped, uses]
termination_by structural w

/-- Elaboration finds the slots that operands use. -/
theorem elabOps_uses (ctx : Ctx) (es : List Expr) (after held : List Place) (copies : List (List Place))
    {order : OperandOrder} {backs : List (Option (List Place))} {live : List Place}
    {turns : List Bool} :
    (elabOps ctx es after held copies order backs live turns).uses = usesList ctx.sl es := by
  match es with
  | [] => simp [elabOps, usesList]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try cases backs.headD none) <;>
      simp [usesList, elabExpr_uses, elabLate_uses, elabOps_uses]
termination_by structural es

/-- Elaboration finds the slots that an operand read late, a subscript or
a literal, uses. -/
theorem elabLate_uses (ctx : Ctx) (e : Expr) (after held : List Place) (due : List Place) :
    (elabLate ctx e after held due).uses = uses ctx.sl e := by
  match e with
  | .call f args => simp [elabLate, Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, uses, elabOps_uses]
  | .temp x v => simp [elabLate, uses, elabLate_uses]
  | .withDrops w .. => simp [elabLate, uses, elabWrapped_uses]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .num _ | .bool _
    | .str _ | .place _ | .transfer _ | .callValue .. | .funRef _ =>
    simp [elabLate]
termination_by structural e

/-- Elaboration finds the slots that the indices of a place use. -/
theorem elabPlaceSum_uses (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) :
    (elabPlaceSum ctx p after defer).1.uses = indexUses ctx.sl p := by
  match p with
  | .var _ => simp [elabPlaceSum, indexUses]
  | .deref _ e => simp [elabPlaceSum, indexUses, elabExpr_uses _ _ e]
  | .field q _ | .transferred q =>
    simp [elabPlaceSum, indexUses, elabPlaceSum_uses _ q]
  | .index q e =>
    simp [elabPlaceSum, indexUses, elabPlaceSum_uses _ q, elabExpr_uses _ _ e]
termination_by structural p
end

mutual
/-- The drops of an expression, listed operands first, are those that it
lists with each operation's first. -/
theorem mem_exprDrops (q : Place) (e : Expr) : q ∈ exprDrops e ↔ q ∈ droppedIn e := by
  match e with
  | .place p | .transfer p | .copy p => simp [exprDrops, droppedIn]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [exprDrops, droppedIn]
  | .callValue _ c args => simp [exprDrops, droppedIn, mem_exprDrops q c, mem_exprsDrops q args]
  | .call _ args | .list _ args | .listInit _ args =>
    simp [exprDrops, droppedIn, mem_exprsDrops q args]
  | .method _ _ args => simp [exprDrops, droppedIn, mem_exprsDrops q args]
  | .unary _ a | .temp _ a => simp [exprDrops, droppedIn, mem_exprDrops q a]
  | .binary _ a b => simp [exprDrops, droppedIn, mem_exprDrops q a, mem_exprDrops q b]
  | .withDrops a _ _ _ => simp [exprDrops, droppedIn, mem_exprDrops q a, or_assoc, or_comm]
termination_by structural e

/-- The same for a list of operands. -/
theorem mem_exprsDrops (q : Place) (es : List Expr) : q ∈ exprsDrops es ↔ q ∈ droppedList es := by
  match es with
  | [] => simp [exprsDrops, droppedList]
  | e :: rest => simp [exprsDrops, droppedList, mem_exprDrops q e, mem_exprsDrops q rest]
termination_by structural es
end

/-- The drops of an index are those of its expression, the releases of its
own read, and the outstanding ones where the wrapper holds them. -/
theorem mem_exprDrops_indexWrap (q : Place) (early : List Place) (i : Expr) (due : List Place)
    (defer : Bool) : q ∈ exprDrops (indexWrap early i due defer) ↔
      q ∈ exprDrops i ∨ q ∈ early ∨ q ∈ (if !defer && early.isEmpty then due else []) := by
  have wrapped : exprDrops (withDropsOf i [] early []) = exprDrops i ++ early := by
    unfold withDropsOf
    split <;> simp_all [exprDrops]
  cases defer <;> cases early <;> cases due <;> simp_all [indexWrap, exprDrops]

mutual
/-- Elaboration finds the slots that the elaborated expression destroys. -/
theorem elabExpr_dropped (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) (s : Place) :
    s ∈ (elabExpr ctx top e after).dropped ↔ s ∈ droppedIn (elabExpr ctx top e after).out := by
  match e with
  | .call _ args | .listInit _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .method p _ args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped,
      elabPlaceSum_dropped _ p]
  | .binary op a b =>
    cases h : shortCircuit op a
    case true => simp [elabExpr, h]
    simp only [elabExpr, h, Bool.false_eq_true, ↓reduceIte]
    split
    · split <;> split <;> simp_all [Elaborated.op, droppedIn_withDropsOf, droppedIn, elabExpr_dropped]
    · (repeat' split) <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn,
        elabExpr_dropped, elabLate_dropped]
  | .unary op a =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabExpr_dropped]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .copy p =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn,
      elabPlaceSum_dropped _ p]
  | .place p | .transfer p =>
    simp [elabExpr, droppedIn, elabPlaceSum_dropped _ p]
  | .callValue t c args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn,
      elabOps_dropped, elabExpr_dropped]
  | .temp x v => simp [elabExpr, droppedIn, elabExpr_dropped]
  | .withDrops w .. => simp [elabExpr, elabWrapped_dropped]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [elabExpr]
termination_by structural e

/-- Elaboration finds the slots that the elaborated operand wrapped with
drops destroys. -/
theorem elabWrapped_dropped (ctx : Ctx) (w : Expr) (pre early post after held due : List Place)
    (s : Place) : s ∈ (elabWrapped ctx w pre early post after held due).dropped ↔
      s ∈ droppedIn (elabWrapped ctx w pre early post after held due).out := by
  match w with
  | .place (.index q i) =>
    by_cases hg : isGetter ctx.prog i <;>
      simp [elabWrapped, elemOut, hg, droppedIn, placeDrops, mem_exprDrops, elabLate_dropped,
        elabExpr_dropped, elabPlaceSum_dropped _ q]
  | .place (.var _) | .place (.deref ..) | .place (.field ..) | .place (.transferred _) | .int _ | .num _
    | .bool _ | .str _ | .transfer _ | .copy _ | .call .. | .method .. | .unary .. | .binary ..
    | .list .. | .listInit .. | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp [elabWrapped]
termination_by structural w

/-- Elaboration finds the slots that the elaborated operands destroy. -/
theorem elabOps_dropped (ctx : Ctx) (es : List Expr) (after held : List Place) (copies : List (List Place)) (s : Place)
    {order : OperandOrder} {backs : List (Option (List Place))} {live : List Place}
    {turns : List Bool} :
    s ∈ (elabOps ctx es after held copies order backs live turns).dropped ↔
      s ∈ droppedList (elabOps ctx es after held copies order backs live turns).out := by
  match es with
  | [] => simp [elabOps, droppedList]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try cases backs.headD none) <;>
      simp [droppedList, elabExpr_dropped, elabLate_dropped, elabOps_dropped]
termination_by structural es

/-- Elaboration finds the slots that the elaborated operand read late, a
subscript or a literal, destroys. -/
theorem elabLate_dropped (ctx : Ctx) (e : Expr) (after held : List Place) (due : List Place) (s : Place) :
    s ∈ (elabLate ctx e after held due).dropped ↔ s ∈ droppedIn (elabLate ctx e after held due).out := by
  match e with
  | .call f args =>
    simp [elabLate, Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, droppedIn_withDropsOf, droppedIn, elabOps_dropped]
  | .temp x v => simp [elabLate, droppedIn, elabLate_dropped]
  | .withDrops w .. => simp [elabLate, elabWrapped_dropped]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .num _ | .bool _
    | .str _ | .place _ | .transfer _ | .callValue .. | .funRef _ =>
    simp [elabLate]
termination_by structural e

/-- Elaboration finds the slots that the elaborated place destroys. -/
theorem elabPlaceSum_dropped (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool)
    (s : Place) : s ∈ (elabPlaceSum ctx p after defer).1.dropped ↔
      s ∈ placeDrops (elabPlaceSum ctx p after defer).1.out := by
  match p with
  | .var _ => simp [elabPlaceSum, placeDrops]
  | .deref _ e => simp [elabPlaceSum, placeDrops, mem_exprDrops, elabExpr_dropped _ _ e]
  | .field q _ | .transferred q =>
    simp [elabPlaceSum, placeDrops, elabPlaceSum_dropped _ q]
  | .index q e =>
    simp only [elabPlaceSum, placeDrops, List.mem_append]
    rw [mem_exprDrops_indexWrap, mem_exprDrops, elabPlaceSum_dropped _ q, elabExpr_dropped _ _ e]
    simp only [or_assoc]
termination_by structural p
end

end MojoGrimoire.Elab
