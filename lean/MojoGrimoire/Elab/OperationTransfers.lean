import MojoGrimoire.Elab.OperationFacts

/-!
Elaboration of the operations of an expression
(`MojoGrimoire.Elab.Operations`) returns, with each elaborated expression
or place, the slots that the input transfers from: they are those of
`transferredIn`. With what `MojoGrimoire.Elab.OperationFacts` proves, the
elaboration of a place is what it would be if it walked each index again
(`elabPlace_index`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- A slot is looked up alike in two lists that hold it alike. -/
theorem contains_iff_of_mem_iff {a b : List Place} {s : Place} (h : s ∈ a ↔ s ∈ b) :
    a.contains s = b.contains s := by
  rw [Bool.eq_iff_iff]; simpa using h

mutual
/-- Which slots consuming methods move from does not depend on which slots
the function owns, nor on whether the expression is in an index. -/
theorem consumedIn_index (ctx : Ctx) (owned : List Place) (e : Expr) (partsOnly : Bool) :
    consumedIn { ctx with owned, indexOwned := true } e partsOnly = consumedIn ctx e partsOnly := by
  have slot : ∀ p m n, consumedSlot { ctx with owned, indexOwned := true } p m n partsOnly =
      consumedSlot ctx p m n partsOnly := fun _ _ _ => rfl
  match e with
  | .method p _ args =>
    simp [consumedIn, slot, consumedIndex_index _ _ p, consumedList_index _ _ args]
  | .call _ args | .list _ args | .listInit _ args =>
    simp [consumedIn, consumedList_index _ _ args]
  | .binary op a b =>
    cases h : shortCircuit op a <;> simp [consumedIn, h, consumedIn_index _ _ a, consumedIn_index _ _ b]
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => simp [consumedIn, consumedIn_index _ _ a]
  | .place p | .transfer p | .copy p => simp [consumedIn, consumedIndex_index _ _ p]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [consumedIn]
  | .callValue _ c args => simp [consumedIn, consumedIn_index _ _ c, consumedList_index _ _ args]
termination_by structural e

/-- The same for the arguments of a call. -/
theorem consumedList_index (ctx : Ctx) (owned : List Place) (es : List Expr) (partsOnly : Bool) :
    consumedList { ctx with owned, indexOwned := true } es partsOnly =
      consumedList ctx es partsOnly := by
  match es with
  | [] => simp [consumedList]
  | e :: rest => simp [consumedList, consumedIn_index _ _ e, consumedList_index _ _ rest]
termination_by structural es

/-- The same for the indices of a place. -/
theorem consumedIndex_index (ctx : Ctx) (owned : List Place) (p : Place) (partsOnly : Bool) :
    consumedIndex { ctx with owned, indexOwned := true } p partsOnly =
      consumedIndex ctx p partsOnly := by
  match p with
  | .var _ => simp [consumedIndex]
  | .deref _ e => simp [consumedIndex, consumedIn_index _ _ e]
  | .field q _ | .transferred q => simp [consumedIndex, consumedIndex_index _ _ q]
  | .index q e => simp [consumedIndex, consumedIndex_index _ _ q, consumedIn_index _ _ e]
termination_by structural p
end

mutual
/-- Which slots consuming methods move from does not depend on whether the
literals in an expression are built in their turn. -/
theorem consumedIn_standing (ctx : Ctx) (b : Bool) (e : Expr) (partsOnly : Bool) :
    consumedIn { ctx with standing := b } e partsOnly = consumedIn ctx e partsOnly := by
  cases e <;> simp only [consumedIn, consumedIn_standing, consumedList_standing,
    consumedIndex_standing] <;> rfl
termination_by structural e

theorem consumedList_standing (ctx : Ctx) (b : Bool) (es : List Expr) (partsOnly : Bool) :
    consumedList { ctx with standing := b } es partsOnly = consumedList ctx es partsOnly := by
  cases es <;> simp only [consumedList, consumedIn_standing, consumedList_standing]
termination_by structural es

theorem consumedIndex_standing (ctx : Ctx) (b : Bool) (p : Place) (partsOnly : Bool) :
    consumedIndex { ctx with standing := b } p partsOnly = consumedIndex ctx p partsOnly := by
  cases p <;> simp only [consumedIndex, consumedIn_standing, consumedIndex_standing]
termination_by structural p
end

theorem consumedIn_plain (ctx : Ctx) (e : Expr) (partsOnly : Bool) :
    consumedIn ctx.plain e partsOnly = consumedIn ctx e partsOnly := by
  unfold Ctx.plain; split
  · exact consumedIn_standing ctx false e partsOnly
  · rfl

theorem consumedIn_valueOf (ctx : Ctx) (e' e : Expr) (partsOnly : Bool) :
    consumedIn (ctx.valueOf e') e partsOnly = consumedIn ctx e partsOnly :=
  consumedIn_standing ctx _ e partsOnly

/-- A slot that an expression transfers from is one that it moves or that a
consuming method moves from, whole or in part. -/
theorem mem_transferredIn (ctx : Ctx) (e : Expr) (s : Place) :
    s ∈ transferredIn ctx e ↔ (s ∈ moves ctx.sl e false ∨ s ∈ moves ctx.sl e true) ∨
      s ∈ consumedIn ctx e false ∨ s ∈ consumedIn ctx e true := by
  simp [transferredIn, mem_union_iff]

/-- Whether an operand among `es` transfers from the slot `s`. -/
def MovedList (ctx : Ctx) (es : List Expr) (s : Place) : Prop :=
  (s ∈ movesList ctx.sl es false ∨ s ∈ movesList ctx.sl es true) ∨
    s ∈ consumedList ctx es false ∨ s ∈ consumedList ctx es true

/-- What a call's `var` arguments transfer, its arguments move. -/
theorem transferredArgs_moved (sl : Slots) (params : List Param) (args : List Expr) (s : Place)
    (h : s ∈ transferredArgs sl false params args) : s ∈ movesList sl args false := by
  induction args generalizing params with
  | nil => cases params <;> simp [transferredArgs] at h
  | cons a rest ih =>
    cases params with
    | nil => simp [transferredArgs] at h
    | cons prm prms =>
      simp only [transferredArgs, mem_union_iff] at h
      simp only [movesList, mem_union_iff]
      rcases h with h | h
      · left
        split at h
        all_goals simp_all [moves, mem_union_iff]
      · exact .inr (ih prms h)

mutual
/-- Elaboration finds the slots that an expression transfers from. -/
theorem elabExpr_transferred (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) (s : Place) :
    s ∈ (elabExpr ctx top e after).transferred ↔ s ∈ transferredIn ctx e := by
  match e with
  | .call f args =>
    have gone : ∀ gone, (∀ x ∈ gone, x ∈ movesList ctx.sl args false) →
        ∀ after held copies order backs live turns,
        (s ∈ union gone (elabOps ctx args after held copies order backs live turns).transferred ↔
          s ∈ transferredIn ctx (.call f args)) := by
      intro gone sub after held copies order backs live turns
      have := sub s
      rw [mem_union_iff, elabOps_transferred _ args, mem_transferredIn]
      simp only [MovedList, moves, consumedIn]
      grind
    simp only [elabExpr, Elaborated.opAt, Elaborated.op]
    refine gone _ (fun x hx => ?_) _ _ _ _ _ _ _
    split at hx
    · exact transferredArgs_moved _ _ _ _ hx
    · simp at hx
  | .callValue t c args =>
    have sub := transferredArgs_moved ctx.sl (valueParams t) args s
    simp only [elabExpr, Elaborated.opAt, Elaborated.op, mem_union_iff,
      elabExpr_transferred _ _ c, elabOps_transferred _ args, mem_transferredIn,
      MovedList, moves, consumedIn]
    grind
  | .method p m args =>
    have gone : ∀ margs, (∀ x ∈ margs, x ∈ movesList ctx.sl args false) → ∀ a b held copies order backs live,
        (s ∈ union (union (consumedSlot ctx p m args.length)
            (union (consumedSlot ctx p m args.length true) margs))
          (union (elabPlaceSum ctx p a false).1.transferred
            (elabOps ctx args b held copies order backs live).transferred) ↔
          s ∈ transferredIn ctx (.method p m args)) := by
      intro margs sub a b held copies order backs live
      have := sub s
      rw [mem_union_iff, mem_union_iff (a := (elabPlaceSum ctx p a false).1.transferred),
        elabPlaceSum_transferred ctx p, elabOps_transferred _ args, mem_transferredIn,
        mem_transferredIn]
      simp only [mem_union_iff, MovedList, moves, consumedIn]
      grind
    simp only [elabExpr, Elaborated.opAt, Elaborated.op]
    refine gone _ (fun x hx => ?_) _ _ _ _ _ _ _
    split at hx
    · exact transferredArgs_moved _ _ _ _ hx
    · simp at hx
  | .binary op a b =>
    cases h : shortCircuit op a
    case true => simp [elabExpr, h, mem_transferredIn, moves, consumedIn]
    simp only [elabExpr, h, Bool.false_eq_true, ↓reduceIte]
    (repeat' split) <;>
      (simp only [Elaborated.op, Elaborated.opAt, mem_union_iff, elabExpr_transferred _ _ a,
        elabExpr_transferred _ _ b, elabLate_transferred _ a, elabLate_transferred _ b,
        mem_transferredIn, moves, consumedIn, h, Bool.false_eq_true, ↓reduceIte]
       grind)
  | .unary _ a =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, elabExpr_transferred _ _ a, mem_transferredIn,
      moves, consumedIn]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, elabOps_transferred _ es, MovedList,
      mem_transferredIn, moves, consumedIn]
  | .listInit _ es =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, elabOps_transferred _ es, MovedList,
      mem_transferredIn, moves, consumedIn]
  | .copy p =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt,
      elabPlaceSum_transferred _ p, mem_transferredIn, moves, consumedIn]
  | .place p =>
    simp [elabExpr, elabPlaceSum_transferred _ p]
  | .transfer p =>
    simp only [elabExpr, mem_union_iff, elabPlaceSum_transferred _ p, mem_transferredIn, moves,
      consumedIn]
    grind
  | .temp x v =>
    simp [elabExpr, elabExpr_transferred _ _ v, mem_transferredIn, moves, consumedIn]
  | .withDrops w .. => simp only [elabExpr, elabWrapped_transferred]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [elabExpr]
termination_by structural e

/-- Elaboration finds the slots that an operand wrapped with drops, the
element of an `Int` read late among them, transfers from. -/
theorem elabWrapped_transferred (ctx : Ctx) (w : Expr) (pre early post after held due : List Place)
    (s : Place) : s ∈ (elabWrapped ctx w pre early post after held due).transferred ↔
      s ∈ transferredIn ctx (.withDrops w pre early post) := by
  match w with
  | .place (.index q i) =>
    by_cases hg : isGetter ctx.prog i <;>
    · simp only [elabWrapped, elemOut, hg, mem_union_iff, elabPlaceSum_transferred _ q,
        elabLate_transferred _ i, elabExpr_transferred _ _ i, ↓reduceIte, Bool.false_eq_true]
      simp only [mem_transferredIn, moves, indexMoves, consumedIn, consumedIndex, mem_union_iff]
      grind
  | .place (.var _) | .place (.deref ..) | .place (.field ..) | .place (.transferred _) | .int _ | .num _
    | .bool _ | .str _ | .transfer _ | .copy _ | .call .. | .method .. | .unary .. | .binary ..
    | .list .. | .listInit .. | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp [elabWrapped]
termination_by structural w

/-- Elaboration finds the slots that operands transfer from. -/
theorem elabOps_transferred (ctx : Ctx) (es : List Expr) (after held : List Place) (copies : List (List Place)) (s : Place)
    {order : OperandOrder} {backs : List (Option (List Place))} {live : List Place}
    {turns : List Bool} :
    s ∈ (elabOps ctx es after held copies order backs live turns).transferred ↔ MovedList ctx es s := by
  match es with
  | [] => simp [elabOps, MovedList, movesList, consumedList]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try cases backs.headD none) <;>
      (try simp only [Option.elim]) <;>
      (simp only [mem_union_iff, elabExpr_transferred _ _ e, elabLate_transferred _ e,
        elabOps_transferred _ rest, MovedList, movesList, consumedList, mem_transferredIn,
        Ctx.plain_sl, consumedIn_plain, Ctx.valueOf_sl, consumedIn_valueOf]
       grind)
termination_by structural es

/-- Elaboration finds the slots that an operand read late, a subscript or a
literal, transfers from. -/
theorem elabLate_transferred (ctx : Ctx) (e : Expr) (after held : List Place) (due : List Place) (s : Place) :
    s ∈ (elabLate ctx e after held due).transferred ↔ s ∈ transferredIn ctx e := by
  match e with
  | .call f args =>
    simp [elabLate, Elaborated.op, Elaborated.opAt, elabOps_transferred _ args, MovedList,
      mem_transferredIn, moves, consumedIn]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, elabOps_transferred _ es, MovedList,
      mem_transferredIn, moves, consumedIn]
  | .temp x v => simp [elabLate, elabLate_transferred _ v, mem_transferredIn, moves, consumedIn]
  | .withDrops w .. => simp only [elabLate, elabWrapped_transferred]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .num _ | .bool _
    | .str _ | .place _ | .transfer _ | .callValue .. | .funRef _ =>
    simp [elabLate]
termination_by structural e

/-- Elaboration finds the slots that the indices of a place transfer
from. -/
theorem elabPlaceSum_transferred (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool)
    (s : Place) : s ∈ (elabPlaceSum ctx p after defer).1.transferred ↔
      s ∈ transferredIn ctx (.place p) := by
  match p with
  | .var _ => simp [elabPlaceSum, mem_transferredIn, moves, indexMoves, consumedIn, consumedIndex]
  | .deref _ e =>
    simp only [elabPlaceSum, elabExpr_transferred _ _ e]
    simp only [mem_transferredIn, moves, indexMoves, consumedIn, consumedIndex]
  | .field q _ | .transferred q =>
    simp only [elabPlaceSum]
    rw [elabPlaceSum_transferred _ q]
    simp only [mem_transferredIn, moves, indexMoves, consumedIn, consumedIndex]
  | .index q e =>
    simp only [elabPlaceSum]
    rw [mem_union_iff, elabPlaceSum_transferred _ q, elabExpr_transferred _ _ e]
    simp only [mem_transferredIn, consumedIn_index]
    simp only [moves, indexMoves, consumedIn, consumedIndex, mem_union_iff]
    grind
termination_by structural p
end

/-- A bare place index releases what walking it again would find
(`indexEarly`). -/
theorem indexEarlyOf_eq (ctx : Ctx) (owned : List Place) (e : Expr) (keep : List Place)
    (b : Bool) :
    indexEarlyOf ctx (isPlace e) (elabExpr { ctx with owned, indexOwned := true } true e keep)
        keep b =
      indexEarly ctx e (elabExpr { ctx with owned, indexOwned := true } true e keep).out keep b := by
  unfold indexEarlyOf indexEarly
  split
  · next h =>
    obtain ⟨p, rfl⟩ := isPlace_iff.mp (Bool.and_eq_true_iff.mp h).2
    simp only [elabExpr, elabPlaceSum_out]
    congr 1
    refine List.filter_congr fun s _ => ?_
    have moved := contains_iff_of_mem_iff (s := s)
      (elabPlaceSum_transferred { ctx with owned, indexOwned := true } p keep false s)
    rw [show transferredIn { ctx with owned, indexOwned := true } (.place p) =
      transferredIn ctx (.place p) by simp only [transferredIn, consumedIn_index]] at moved
    have gone := elabPlaceSum_dropped { ctx with owned, indexOwned := true } p keep false s
    rw [elabPlaceSum_out] at gone
    have inside := contains_iff_of_mem_iff (s := s)
      (a := (elabPlaceSum { ctx with owned, indexOwned := true } p keep false).1.dropped)
      (b := union (droppedIn (.place (elabPlace { ctx with owned, indexOwned := true } p keep
          false).1))
        (placeDrops (elabPlace { ctx with owned, indexOwned := true } p keep false).1))
      (by simpa [droppedIn, mem_union_iff] using gone)
    rw [moved, inside, elabPlaceSum_uses, uses]
  · rfl

/-- A bare variable has no index. -/
theorem elabPlace_var (ctx : Ctx) (x : Name) (after : List Place) (defer : Bool) :
    elabPlace ctx (.var x) after defer = (.var x, []) := rfl

/-- A field of a place has the place's indices. -/
theorem elabPlace_field (ctx : Ctx) (q : Place) (f : Name) (after : List Place) (defer : Bool) :
    elabPlace ctx (.field q f) after defer =
      (.field (elabPlace ctx q after false).1 f, []) := rfl

/-- A transferred place has the place's indices. -/
theorem elabPlace_transferred (ctx : Ctx) (q : Place) (after : List Place) (defer : Bool) :
    elabPlace ctx (.transferred q) after defer =
      (.transferred (elabPlace ctx q after false).1, []) := rfl

/-- An element is elaborated as if the place it indexes and its index were
walked again for what they use and release. -/
theorem elabPlace_index (ctx : Ctx) (q : Place) (e : Expr) (after : List Place) (defer : Bool) :
    elabPlace ctx (.index q e) after defer =
      (let keep := union after (ctx.sl.of q)
       let base := (elabPlace ctx q (union keep (uses ctx.sl e)) false).1
       let temps := (tempsIn e).reverse
       let owned := union ctx.owned temps
       let i := elabExpr { ctx with owned, indexOwned := true } true e keep
       let due := union (if defer then [] else referents ctx e (keep ++ i.dropped ++ i.transferred))
         (diff (diff temps i.dropped) after)
       let out := indexExpr ctx e keep true i.out due defer
       if defer then (.index base out, due) else (.index base out, [])) := by
  simp only [elabPlace, elabPlaceSum, elabExpr_uses, indexEarlyOf_eq, indexExpr]
  cases defer <;> rfl

end MojoGrimoire.Elab
