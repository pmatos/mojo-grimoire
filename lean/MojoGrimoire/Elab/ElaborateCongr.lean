import MojoGrimoire.Elab.Assign
import MojoGrimoire.Elab.LiveTreeInputs

/-!
Elaboration depends only on which slots are live after an expression or a
statement, not on the order in which they are listed. Each list of live
slots is read through `contains`, filters the slots a function owns in
their fixed order, or is joined with others into such a list. So two lists
with the same members (`SameMembers`) give the same elaborated expression,
operands, place, `print` operands and assignment. `MojoGrimoire.Elab.ElaborateTree`
builds on these to show that elaboration from summaries gives the same
statements.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- What an operation destroys depends on the members of the slots live once it is done, and
the slots live once its operands are evaluated have the same members. -/
theorem opDrops_congr (owned : List Place) (direct : List (List Place × Bool)) {A A' : List Place}
    (h : SameMembers A A') :
    (opDrops owned direct A).1 = (opDrops owned direct A').1 ∧
      (opDrops owned direct A).2.1 = (opDrops owned direct A').2.1 ∧
      SameMembers (opDrops owned direct A).2.2 (opDrops owned direct A').2.2 := by
  have hl := SameMembers.union h (SameMembers.refl ((direct.filter (!·.2)).foldl (fun acc d => union acc d.1) []))
  have hw := SameMembers.union hl
    (SameMembers.refl ((direct.filter (·.2)).foldl (fun acc d => union (diff acc d.1) d.1) []))
  refine ⟨?_, ?_, SameMembers.union hw fun d => ?_⟩
  · simp only [opDrops]
    congr 1
    exact List.filter_congr fun x _ => by rw [hl]
  · simp only [opDrops]
    congr 1
    exact List.filter_congr fun x _ => by rw [h]
  · refine congrArg (·.contains d) (List.filter_congr fun q _ => ?_)
    simp only [h _, List.any_filter]
    exact any_congr_contains hw _

/-- What an index releases depends on the members of the slots it keeps. -/
theorem indexEarly_congr (ctx : Ctx) (e out : Expr) {k k' : List Place} (h : SameMembers k k') (b : Bool) :
    indexEarly ctx e out k b = indexEarly ctx e out k' b := by
  simp only [indexEarly]
  split
  · congr 1; exact List.filter_congr fun x _ => by rw [h]
  · rfl

/-- The same for the releases read from the index's elaboration. -/
theorem indexEarlyOf_congr (ctx : Ctx) (bare : Bool) (i : Elaborated Expr) {k k' : List Place}
    (h : SameMembers k k') (b : Bool) :
    indexEarlyOf ctx bare i k b = indexEarlyOf ctx bare i k' b := by
  simp only [indexEarlyOf]
  split
  · congr 1; exact List.filter_congr fun x _ => by rw [h]
  · rfl

/-- What an index that returns a reference ends depends on the members of the slots kept. -/
theorem referents_congr (ctx : Ctx) (e : Expr) {k k' : List Place} (h : SameMembers k k') (l : List Place) :
    referents ctx e (k ++ l) = referents ctx e (k' ++ l) := by
  have hk (s : Place) : (k ++ l).contains s = (k' ++ l).contains s := by
    simp only [List.contains_append, h s]
  simp only [referents, hk]

/-- An index expression depends on the members of the slots it keeps. -/
theorem indexExpr_congr (ctx : Ctx) (e : Expr) {k k' : List Place} (h : SameMembers k k') (b : Bool)
    (i : Expr) (due : List Place) (defer : Bool) :
    indexExpr ctx e k b i due defer = indexExpr ctx e k' b i due defer := by
  simp only [indexExpr, indexEarly_congr ctx e i h b]

/-- What lives past an operand depends on the members of the slots live, not on their order. -/
theorem live_congr (order : OperandOrder) {A A' : List Place} (h : SameMembers A A') :
    SameMembers (order.live A) (order.live A') := by
  unfold OperandOrder.live
  split
  · exact SameMembers.union h (SameMembers.refl _)
  · exact h

mutual
/-- *Theorem: elaboration reads only which slots are live.* An elaborated expression depends on
the members of the slots live once it is evaluated, not on their order. -/
theorem elabExpr_congr (ctx : Ctx) (top : Bool) (e : Expr) {A A' : List Place} (h : SameMembers A A') :
    elabExpr ctx top e A = elabExpr ctx top e A' := by
  match e with
  | .call f args =>
    have hd := opDrops_congr ctx.owned
      (directArgs ctx args (callModes ctx.prog f) ++ mutHeld ctx args (callParams ctx.prog f))
      (SameMembers.union h (SameMembers.refl (backUses (backReads ctx args (callParams ctx.prog f)))))
    simp only [elabExpr]
    rw [hd.1, hd.2.1, elabOps_congr ctx args (SameMembers.union hd.2.2 (SameMembers.refl _))
      (SameMembers.refl []) h]
  | .callValue t c args =>
    have hd := opDrops_congr ctx.owned (directArgs ctx (c :: args) (valueModes ctx.prog t c))
      (SameMembers.union h (SameMembers.refl (backUses (backReads ctx args (valueParams t)))))
    have hu := SameMembers.union hd.2.2 (SameMembers.refl (transferredArgs ctx.sl false (valueParams t) args))
    simp only [elabExpr]
    rw [hd.1, hd.2.1, elabOps_congr ctx args hu (SameMembers.refl []) h,
      elabExpr_congr ctx false c (SameMembers.union hu (SameMembers.refl _))]
  | .method p m args =>
    have hd := opDrops_congr ctx.owned (receiverOperand ctx p m (methodModes ctx.prog ctx.env p m args.length).1 ::
      methodArgs ctx p m args (methodModes ctx.prog ctx.env p m args.length).2)
      (SameMembers.union h (SameMembers.refl (backUses (backReads ctx args
        ((methodSigOn ctx.prog ctx.env p m args.length).elim [] (·.params))))))
    simp only [elabExpr]
    rw [hd.1, hd.2.1, elabOps_congr ctx args (SameMembers.union hd.2.2 (SameMembers.refl _))
      (SameMembers.refl []) h,
      elabPlaceSum_congr ctx p (SameMembers.union hd.2.2 (SameMembers.refl _)) false]
  | .binary op a b =>
    simp only [elabExpr]
    split
    · rfl
    split
    · rw [elabExpr_congr ctx false b (SameMembers.union (SameMembers.union h (SameMembers.refl _))
        (SameMembers.refl _))]
      have hd := opDrops_congr ctx.owned [if isGetter ctx.prog a then locOperand ctx a true else directOf ctx a true,
        ((elabExpr ctx false b (union (union A' (opKeep ctx b)) (literalReads ctx a))).uses, false)] h
      rw [hd.1, hd.2.1, elabExpr_congr ctx false a hd.2.2]
    · have hd := opDrops_congr ctx.owned (comparedArgs ctx [a, b]
        [((refSlots ctx.prog ctx.sl ctx.env a).2.bind (seqCompare op)).isNone,
         ((refSlots ctx.prog ctx.sl ctx.env b).2.bind (seqCompare op)).isNone]) h
      have hu := fun X => SameMembers.union hd.2.2 (SameMembers.refl X)
      rw [hd.1, hd.2.1]
      rw [elabLate_congr ctx b (hu (firstLoadUses ctx a b)) (SameMembers.refl _),
        elabExpr_congr ctx false b (hu _), elabLate_congr ctx a (hu _) (SameMembers.refl _),
        elabLate_congr ctx a (hu (secondLoadUses ctx a b)) (SameMembers.refl _),
        elabExpr_congr ctx false a (hu _)]
  | .unary op a =>
    have hd := opDrops_congr ctx.owned (directArgs ctx [a] [true]) h
    simp only [elabExpr]
    rw [hd.1, hd.2.1, elabExpr_congr ctx false a hd.2.2]
  | .list t es =>
    have hd := opDrops_congr ctx.owned (directArgs ctx (literalOrder ctx.prog (es.filter (!ctx.inTurn ·))) (elementModes t es)) h
    have hk : SameMembers (if top then union A (opKeep ctx (.list t es)) else A)
        (if top then union A' (opKeep ctx (.list t es)) else A') := by
      split
      · exact SameMembers.union h (SameMembers.refl _)
      · exact h
    simp only [elabExpr]
    rw [hd.1, hd.2.1, elabOps_congr ctx es (SameMembers.union hd.2.2 (SameMembers.refl _)) (SameMembers.refl [])
        (SameMembers.refl []),
      elabOps_congr ctx es hk (SameMembers.refl []) (SameMembers.refl [])]
  | .listInit u es =>
    have hd := opDrops_congr ctx.owned (directArgs ctx es []) h
    simp only [elabExpr]
    rw [hd.1, hd.2.1, elabOps_congr ctx es hd.2.2 (SameMembers.refl []) (SameMembers.refl [])]
  | .copy p =>
    have hd := opDrops_congr ctx.owned [directOf ctx (.place p) false] h
    simp only [elabExpr]
    rw [hd.1, hd.2.1, elabPlaceSum_congr ctx p hd.2.2 false]
  | .temp x v => simp only [elabExpr]; rw [elabExpr_congr ctx false v h]
  | .place p => simp only [elabExpr]; rw [elabPlaceSum_congr ctx p h false]
  | .transfer p => simp only [elabExpr]; rw [elabPlaceSum_congr ctx p h false]
  | .withDrops w pre early post =>
    simp only [elabExpr]; rw [elabWrapped_congr ctx w pre early post h (SameMembers.refl [])]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp only [elabExpr]
termination_by structural e

/-- An operand wrapped with drops, the element of an `Int` read late among
them, depends on the members of the slots live once it is read and of
those held while it is evaluated. -/
theorem elabWrapped_congr (ctx : Ctx) (w : Expr) (pre early post : List Place) {A A' H H' : List Place}
    (h : SameMembers A A') (hh : SameMembers H H') {due : List Place} :
    elabWrapped ctx w pre early post A H due = elabWrapped ctx w pre early post A' H' due := by
  match w with
  | .place (.index q i) =>
    have hd := opDrops_congr ctx.owned (directArgs ctx [.place q, i] [false, true])
      (SameMembers.diff (SameMembers.union h (SameMembers.refl ((indexUses ctx.sl q).filter (uses ctx.sl i).contains)))
        (SameMembers.refl (due.filter (placeUses ctx [.place q, i]).contains)))
    have hu := SameMembers.union hd.2.2 hh
    simp only [elabWrapped, elemPlan, getterPlan, elemOut]
    rw [hd.1, hd.2.1, elabLate_congr ctx i (SameMembers.union hd.2.2 (SameMembers.refl _)) hh,
      elabExpr_congr ctx false i hu,
      elabPlaceSum_congr ctx q (SameMembers.union hu (SameMembers.refl _)) false, SameMembers.diff_right _ h]
  | .place (.var _) | .place (.deref ..) | .place (.field ..) | .place (.transferred _) | .int _ | .num _
    | .bool _ | .str _ | .transfer _ | .copy _ | .call .. | .method .. | .unary .. | .binary ..
    | .list .. | .listInit .. | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp only [elabWrapped]
termination_by structural w

/-- Elaborated operands depend on the members of the slots live once they are read and of those
the subscripts read late before them use. -/
theorem elabOps_congr (ctx : Ctx) (es : List Expr) {A A' H H' : List Place} (h : SameMembers A A')
    (hh : SameMembers H H') {copies : List (List Place)} {order : OperandOrder}
    {backs : List (Option (List Place))} {C C' : List Place} (hc : SameMembers C C')
    {turns : List Bool} :
    elabOps ctx es A H copies order backs C turns = elabOps ctx es A' H' copies order backs C' turns := by
  match es with
  | [] => simp only [elabOps]
  | e :: rest =>
    simp only [elabOps]
    have hu := fun X => SameMembers.union hh (SameMembers.refl X)
    have h₀ := h
    replace h := live_congr order h
    rw [elabExpr_congr (ctx.valueOf e) false e (SameMembers.union h hh)]
    cases ht : (ctx.inTurn e || turns.headD false) <;> cases hg : isGetter ctx.prog e <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte]) <;>
      (first | rw [elabOps_congr ctx rest h₀ (hu _) hc] | rw [elabOps_congr ctx rest h₀ hh hc]) <;>
      cases hl : lateValue ctx.prog e <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;>
      (try cases hw : (wrapLiteral e || !(copies.headD []).isEmpty)) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;>
      (try cases hb : backs.headD none) <;> (try simp only [Option.elim]) <;>
      first
      | rw [elabLate_congr ctx.plain e (SameMembers.union hc (SameMembers.refl _))
          (SameMembers.union (hu _) (SameMembers.union h (SameMembers.refl _)))]
      | rw [elabExpr_congr ctx false e (SameMembers.union (SameMembers.union h hh) (SameMembers.refl _))]
      | rw [elabExpr_congr ctx.plain false e (SameMembers.union (SameMembers.union h hh) (SameMembers.refl _))]
      | rw [elabLate_congr ctx.plain e (SameMembers.union h (SameMembers.refl _)) (hu _)]
termination_by structural es

/-- An operand read late depends on the members of the slots live once it is read and of those
held while it is evaluated. -/
theorem elabLate_congr (ctx : Ctx) (e : Expr) {A A' H H' : List Place} (h : SameMembers A A')
    (hh : SameMembers H H') {due : List Place} :
    elabLate ctx e A H due = elabLate ctx e A' H' due := by
  match e with
  | .call f args =>
    have hd := opDrops_congr ctx.owned (directArgs ctx args (callModes ctx.prog f))
      (SameMembers.diff h (SameMembers.refl (due.filter (placeUses ctx args).contains)))
    simp only [elabLate, getterPlan]
    rw [hd.1, hd.2.1, elabOps_congr ctx args hd.2.2 hh (SameMembers.refl [])]
  | .list t es =>
    have hd := opDrops_congr ctx.owned (directArgs ctx (literalOrder ctx.prog es) (es.map fun _ => true))
      (SameMembers.diff h (SameMembers.refl (due.filter (literalReads ctx (.list t es) ++ (directArgs ctx (literalOrder ctx.prog es) (es.map fun _ => true)).flatMap (·.1)).contains)))
    simp only [elabLate]
    rw [hd.1, hd.2.1, elabOps_congr ctx es (SameMembers.union hd.2.2 (SameMembers.refl _)) hh (SameMembers.refl []),
      elabOps_congr ctx es h hh (SameMembers.refl [])]
  | .temp x v => simp only [elabLate]; rw [elabLate_congr ctx v h hh]
  | .withDrops w pre early post => simp only [elabLate]; rw [elabWrapped_congr ctx w pre early post h hh]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .num _ | .bool _
    | .str _ | .place _ | .transfer _ | .callValue .. | .funRef _ => simp only [elabLate]
termination_by structural e

/-- The elaboration of a place depends on the members of the slots live once
it is read. -/
theorem elabPlaceSum_congr (ctx : Ctx) (p : Place) {A A' : List Place} (h : SameMembers A A')
    (defer : Bool) : elabPlaceSum ctx p A defer = elabPlaceSum ctx p A' defer := by
  match p with
  | .var _ => simp only [elabPlaceSum]
  | .deref x e =>
    simp only [elabPlaceSum]
    rw [elabExpr_congr ctx false e (SameMembers.union h (SameMembers.refl _))]
  | .field q f => simp only [elabPlaceSum]; rw [elabPlaceSum_congr ctx q h false]
  | .transferred q => simp only [elabPlaceSum]; rw [elabPlaceSum_congr ctx q h false]
  | .index q e =>
    have hk : SameMembers (union A (ctx.sl.of q)) (union A' (ctx.sl.of q)) :=
      SameMembers.union h (SameMembers.refl _)
    simp only [elabPlaceSum]
    rw [elabExpr_congr _ true e hk,
      elabPlaceSum_congr ctx q (SameMembers.union hk (SameMembers.refl _)) false,
      indexEarlyOf_congr ctx _ _ hk, SameMembers.diff_right _ h]
    simp only [List.append_assoc, referents_congr ctx e hk]
termination_by structural p
end

/-- An elaborated place depends on the members of the slots live once it is
read. -/
theorem elabPlace_congr (ctx : Ctx) (p : Place) {A A' : List Place} (h : SameMembers A A') (defer : Bool) :
    elabPlace ctx p A defer = elabPlace ctx p A' defer := by
  simp only [elabPlace, elabPlaceSum_congr ctx p h defer]

/-- The slots dying at a statement depend on the members of those live after it. -/
theorem dying_congr (sl : Slots) (s : Stmt) (gone : List Place) {A A' : List Place} (h : SameMembers A A') :
    dying sl s gone A = dying sl s gone A' := by
  simp only [dying]; exact SameMembers.diff_right _ h

/-- The parts a statement leaves in place depend on the members of the slots live after it. -/
theorem retained_congr (sl : Slots) (mw : List Place) {A A' : List Place} (h : SameMembers A A') (s : Stmt) :
    retained sl mw A s = retained sl mw A' s := by
  simp only [retained]; exact List.filter_congr fun x _ => by rw [any_congr_contains h]

/-- The drops of a set of slots depend on its members. -/
theorem drops_congr (owned : List Place) {d d' : List Place} (h : SameMembers d d') (f : Place → Bool) :
    drops owned d f = drops owned d' f := by
  simp only [drops]; rw [List.filter_congr fun x _ => h x]

/-- The drops after a statement depend on the members of the set of dying slots. -/
theorem dropsAfter_congr (ctx : Ctx) (kept : List (List Place)) {d d' : List Place} (h : SameMembers d d')
    (f : Place → Bool) : dropsAfter ctx kept d f = dropsAfter ctx kept d' f := by
  simp only [dropsAfter]
  rw [List.filter_congr fun x _ => h x]

/-- The operands of `print` depend on the members of the slots live once it reads them. -/
theorem elabPrintOps_congr (ctx : Ctx) (args : List Expr) {A A' : List Place} (h : SameMembers A A') :
    ∀ es, elabPrintOps ctx args A es = elabPrintOps ctx args A' es
  | [] => rfl
  | e :: rest => by
    have hu := fun X => SameMembers.union h (SameMembers.refl X)
    simp only [elabPrintOps]
    rw [elabPrintOps_congr ctx args h rest]
    cases isGetter ctx.prog e <;> (try cases wrapLiteral e) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first
      | rw [elabLate_congr ctx e (SameMembers.union (hu _) (SameMembers.refl _)) (SameMembers.refl _)]
      | rw [elabLate_congr ctx e (hu _) (SameMembers.refl _)]
      | rw [elabExpr_congr ctx false e (SameMembers.union (SameMembers.union (hu _) (SameMembers.refl _))
          (SameMembers.refl _))]

/-- The operands of `print` depend on the members of the slots live after it. -/
theorem elabPrintArgs_congr (ctx : Ctx) (args : List Expr) {A A' : List Place} (h : SameMembers A A') :
    elabPrintArgs ctx args A = elabPrintArgs ctx args A' := by
  simp only [elabPrintArgs]
  exact elabPrintOps_congr ctx args (SameMembers.union h (SameMembers.refl _)) args

/-- An assignment depends on the members of the slots live after it. -/
theorem elabAssign_congr (ctx : Ctx) (p : Place) (e : Expr) {A A' : List Place} (h : SameMembers A A') :
    elabAssign ctx p e A = elabAssign ctx p e A' := by
  simp only [elabAssign, elabAssignWith]
  rw [any_congr_contains h]
  have hlive := SameMembers.union (SameMembers.union (SameMembers.union (SameMembers.diff h (SameMembers.refl
    (if ctx.sl.isSlot p then ctx.sl.defines p else []))) (SameMembers.refl
    (if ctx.sl.isSlot p then ctx.sl.above p else ctx.sl.named p))) (SameMembers.refl
    (if (if ctx.sl.isSlot p then ctx.sl.above p else ctx.sl.named p).isEmpty ||
        A'.any (fun r => (splitPlace r).1 == (splitPlace p).1) then [] else
      (ctx.sl.partsUnder (splitPlace p).1).filter fun r => r != p && !belowPlace p r)))
    (SameMembers.refl (lateIndexSlots ctx true p).flatten)
  rw [elabPlace_congr ctx p (SameMembers.union h (SameMembers.refl _)), elabExpr_congr _ _ e (SameMembers.union hlive (SameMembers.refl _)),
    dying_congr _ _ _ h, retained_congr _ _ h, SameMembers.diff_right (indexTemps p).reverse h]
  rw [List.filter_congr fun x _ => SameMembers.diff (SameMembers.refl _)
    (SameMembers.union (SameMembers.refl _) (SameMembers.union (SameMembers.refl _) hlive)) x]

end MojoGrimoire.Elab
