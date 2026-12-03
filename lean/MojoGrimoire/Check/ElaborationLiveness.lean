import MojoGrimoire.Check.ElaborationLivenessInput

/-!
Lifetime elaboration releases a slot once its value is dead. For any source place in the
list of slots live after an expression, the whole cleanup schedule contains
no equal target. The elaborator represents storage dependencies by its
canonical slots, including separate receiver fields in destructors. Temporary naming is included. The
proof follows short-circuit paths, deferred getters and index expressions,
using the complete cleanup traversal from the executable IR checker.
-/

namespace MojoGrimoire.Check.ExpressionLiveness

open MojoGrimoire.Core MojoGrimoire.Elab

theorem live_union_left (q : Place) (a b : List Place) (h : a.contains q = true) :
    (union a b).contains q = true := by simp [union, List.contains_append, h]

theorem absent_diff_of_absent (q : Place) (a b : List Place) (h : q ∉ a) : q ∉ diff a b := by simp [diff, h]

/-- A slot live after the call survives both pre- and post-operation
cleanup and is live while evaluating the operands. -/
theorem opDrops_keeps (q : Place) (owned : List Place) (direct : List (List Place × Bool)) (after : List Place)
    (h : after.contains q = true) : let d := opDrops owned direct after
      q ∉ d.1 ∧ q ∉ d.2.1 ∧ d.2.2.contains q = true := by
  simp [opDrops, union, List.contains_append, h]

theorem withDropsOf_keeps (q : Place) (e : Expr) (pre early post : List Place)
    (a : q ∉ pre) (b : q ∉ early) (c : q ∉ post) (inner : q ∉ exprDrops e) :
    q ∉ exprDrops (withDropsOf e pre early post) := by
  unfold withDropsOf
  split <;> simp [exprDrops, a, b, c, inner]

theorem opAt_keeps (ctx : Ctx) (q : Place) (top : Bool) (src e : Expr) (used pre post inner moved : List Place)
    (a : q ∉ pre) (b : q ∉ post) (c : q ∉ exprDrops e) :
    q ∉ exprDrops (Elaborated.opAt ctx top src e used pre post inner moved).out := by
  cases top <;> apply withDropsOf_keeps <;> simp [splitPost, diff, a, b, c]

mutual
/-- The complete cleanup traversal of a lowered expression leaves a live
slot out of every cleanup, when no explicit input operation already targets
it. This traversal includes indices, deferred getters and conditional operands. -/
theorem elabExpr_keeps (ctx : Ctx) (q : Place) (top : Bool) (e : Expr) (after : List Place)
    (live : after.contains q = true) (clear : q ∉ inputExprSlots e) : q ∉ exprDrops (elabExpr ctx top e after).out := by
  match e with
  | .call f args =>
    obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned (directArgs ctx args (callModes ctx.prog f)) after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabOps_keeps ctx q args _ [] keep clear)
  | .method p m args =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned
      (directOf ctx (.place p) (methodModes ctx.prog ctx.env p m args.length).1 ::
      directArgs ctx args (methodModes ctx.prog ctx.env p m args.length).2) after live
    simp only [elabExpr]
    apply opAt_keeps _ _ _ _ _ _ _ _ _ _ (absent_diff_of_absent _ _ _ first) (absent_diff_of_absent _ _ _ last)
    simp only [exprDrops, List.mem_append, not_or]
    exact ⟨(elabPlace_keeps ctx q p _ false (live_union_left _ _ _ keep) clear.1).1, elabOps_keeps ctx q args _ [] keep clear.2⟩
  | .binary op a b =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    simp only [elabExpr]
    split
    · let d := opDrops ctx.owned [(if isGetter ctx.prog a then locOperand ctx a true else directOf ctx a true),
          ((elabExpr ctx false b (union after (opKeep ctx b))).uses, false)] after
      obtain ⟨first, last, keep⟩ : q ∉ d.1 ∧ q ∉ d.2.1 ∧ d.2.2.contains q = true := opDrops_keeps _ _ _ _ live
      have left := elabExpr_keeps ctx q false a d.2.2 keep clear.1
      have right := elabExpr_keeps ctx q false b (union after (opKeep ctx b)) (live_union_left _ _ _ live) clear.2
      apply withDropsOf_keeps _ _ _ _ _ first (by simp) last
      simp only [exprDrops, List.mem_append, not_or]
      constructor
      · exact left
      · let rb := elabExpr ctx false b (union after (opKeep ctx b))
        let rest := diff (diff d.2.1 rb.dropped) rb.transferred
        change q ∉ exprDrops (if rest.isEmpty then rb.out else .withDrops (.withDrops rb.out [] [] []) [] [] rest)
        by_cases noDrop : rest.isEmpty = true
        · rw [ite_eq_left noDrop]; exact right
        · rw [ite_eq_right noDrop]
          simp only [exprDrops, List.append_nil, List.mem_append, not_or]
          exact ⟨right, absent_diff_of_absent _ _ _ (absent_diff_of_absent _ _ _ last)⟩
    · let byVal := fun e => ((refSlots ctx.prog ctx.sl ctx.env e).2.bind (seqCompare op)).isNone
      obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned (directArgs ctx [a,b] [byVal a,byVal b]) after live
      apply opAt_keeps _ _ _ _ _ _ _ _ _ _ first last
      simp only [exprDrops, List.mem_append, not_or]
      constructor
      · split
        · exact elabLate_keeps ctx q a _ _ (live_union_left _ _ _ keep) clear.1
        · exact elabExpr_keeps ctx q false a _ (live_union_left _ _ _ keep) clear.1
      · split
        · exact elabLate_keeps ctx q b _ _ keep clear.2
        · exact elabExpr_keeps ctx q false b _ (live_union_left _ _ _ keep) clear.2
  | .unary op a =>
    obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned (directArgs ctx [a] [true]) after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabExpr_keeps ctx q false a _ keep clear)
  | .list t es =>
    simp only [elabExpr]
    split
    · exact elabOps_keeps ctx q es after [] live clear
    · obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned (directArgs ctx es (es.map fun _ => true)) after live
      exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabOps_keeps ctx q es _ [] keep clear)
  | .listInit t es =>
    obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned (directArgs ctx es []) after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabOps_keeps ctx q es _ [] keep clear)
  | .copy p =>
    obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned [directOf ctx (.place p) false] after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabPlace_keeps ctx q p _ false keep clear).1
  | .temp x val =>
    have cv : q ∉ inputExprSlots val := fun h => clear (List.mem_cons_of_mem _ h)
    simp only [elabExpr, exprDrops]; exact elabExpr_keeps ctx q false val after live cv
  | .place p | .transfer p => simp only [elabExpr, exprDrops]; exact (elabPlace_keeps ctx q p after false live clear).1
  | .int _ | .bool _ | .str _ | .withDrops .. => simpa only [elabExpr] using (existingExprEffects _ _ clear).1
termination_by structural e

theorem elabOps_keeps (ctx : Ctx) (q : Place) (es : List Expr) (after held : List Place)
    (live : after.contains q = true) (clear : q ∉ inputOperandSlots es) : q ∉ exprsDrops (elabOps ctx es after held).out := by
  match es with
  | [] => simp [elabOps, exprsDrops]
  | e :: rest =>
    simp only [inputOperandSlots, List.mem_append, not_or] at clear
    simp only [elabOps, exprsDrops, List.mem_append, not_or]
    constructor
    · split
      · exact elabLate_keeps ctx q e _ _ (live_union_left _ _ _ live) clear.1
      · exact elabExpr_keeps ctx q false e _ (live_union_left _ _ _ (live_union_left _ _ _ live)) clear.1
    · exact elabOps_keeps ctx q rest after _ live clear.2
termination_by structural es

theorem elabLate_keeps (ctx : Ctx) (q : Place) (e : Expr) (after held : List Place)
    (live : after.contains q = true) (clear : q ∉ inputExprSlots e) : q ∉ exprDrops (elabLate ctx e after held).out := by
  match e with
  | .call f args =>
    obtain ⟨first, last, keep⟩ := opDrops_keeps q ctx.owned (directArgs ctx args (callModes ctx.prog f)) after live
    simp only [elabLate]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabOps_keeps ctx q args _ held keep clear)
  | .method .. | .binary .. | .unary .. | .list .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .temp .. => simpa only [elabLate] using (existingExprEffects _ _ clear).1
termination_by structural e

/-- A live input slot is absent both from a lowered subscript and from the
cleanup retained for the store when the integer index loads late. -/
theorem elabPlace_keeps (ctx : Ctx) (q : Place) (p : Place) (after : List Place) (defer : Bool)
    (live : after.contains q = true) (clear : q ∉ inputPlaceSlots p) :
    q ∉ placeDrops (elabPlace ctx p after defer).1 ∧ q ∉ (elabPlace ctx p after defer).2 := by
  match p with
  | .var _ => simp [elabPlace, placeDrops]
  | .field a f | .transferred a => simp [elabPlace, placeDrops, (elabPlace_keeps ctx q a after false live clear).1]
  | .index a e =>
    simp only [inputPlaceSlots, List.mem_append, not_or] at clear
    let keep := union after (ctx.sl.of a)
    have liveKeep : keep.contains q = true := live_union_left _ _ _ live
    have base := (elabPlace_keeps ctx q a (union keep (uses ctx.sl e)) false (live_union_left _ _ _ liveKeep) clear.1).1
    let owned := union (ctx.owned.filter (transferredIn ctx e).contains) (tempsIn e).reverse
    have index := elabExpr_keeps {ctx with owned} q true e keep liveKeep clear.2
    have temps : q ∉ (tempsIn e).reverse := by simpa using (existingExprEffects _ _ clear.2).2
    have due := absent_diff_of_absent q _ (elabExpr {ctx with owned} true e keep).dropped temps
    simp only [elabPlace]
    split
    · exact ⟨by simpa only [placeDrops, List.mem_append, not_or] using And.intro base index, due⟩
    · split
      · exact ⟨by simpa only [placeDrops, List.mem_append, not_or] using And.intro base index, by simp⟩
      · simpa only [placeDrops, exprDrops, List.append_nil, List.mem_append, List.not_mem_nil, not_false_eq_true, and_true, not_or] using
          And.intro base (And.intro index due)
termination_by structural p
end
/-- Naming temporaries and elaborating a source expression produces no cleanup
target equal to a source place in its live list. Storage dependencies use
the canonical slots supplied by the elaborator. -/
theorem sourceExpr_keeps_live_slot (ctx : Ctx) (q : Place) (ordinary : q.sourceSyntax = true) (acc : Temps) (top : Bool)
    (e : Expr) (source : e.sourceSyntax = true) (after : List Place) (live : after.contains q = true) :
    q ∉ exprDrops (elabExpr ctx top (tempExpr ctx.prog ctx.env acc e).1 after).out := by
  apply elabExpr_keeps _ _ _ _ _ live
  exact tempExpr_keeps_source_slot _ _ _ ordinary _ _ (by simp [sourceExprSlots_empty e source])

end MojoGrimoire.Check.ExpressionLiveness
