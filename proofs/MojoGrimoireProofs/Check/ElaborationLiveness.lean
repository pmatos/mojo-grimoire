import MojoGrimoireProofs.Check.ElaborationLivenessInput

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
  unfold opDrops
  dsimp only
  refine ⟨not_mem_outerOnly ?_, not_mem_outerOnly ?_, ?_⟩ <;>
    simp [union, List.contains_append, h]

theorem withDropsOf_keeps (q : Place) (e : Expr) (pre early post : List Place)
    (a : q ∉ pre) (b : q ∉ early) (c : q ∉ post) (inner : q ∉ exprDrops e) :
    q ∉ exprDrops (withDropsOf e pre early post) := by
  unfold withDropsOf
  split <;> simp [exprDrops, a, b, c, inner]

theorem opAt_keeps (ctx : Ctx) (q : Place) (top : Bool) (src e : Expr) (used pre post inner moved : List Place)
    (a : q ∉ pre) (b : q ∉ post) (c : q ∉ exprDrops e) :
    q ∉ exprDrops (Elaborated.opAt ctx top src e used pre post inner moved).out := by
  cases top <;> apply withDropsOf_keeps <;> simp [splitPost, diff, a, b, c]

/-- A place cannot be chosen for cleanup if it is live afterward or absent
from the owned slots. The relative premise also handles nested subscript contexts. -/
abbrev Protected (q : Place) (owned after : List Place) := q ∉ owned ∨ after.contains q = true

theorem protected_union_left (q : Place) {owned : List Place} (a b : List Place) (h : Protected q owned a) :
    Protected q owned (union a b) := h.imp_right (live_union_left q a b)

theorem opDrops_protects (q : Place) (owned : List Place) (direct : List (List Place × Bool)) (after : List Place)
    (h : Protected q owned after) : let d := opDrops owned direct after
      q ∉ d.1 ∧ q ∉ d.2.1 ∧ Protected q owned d.2.2 := by
  rcases h with absent | live
  · unfold opDrops
    dsimp only
    haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
    have hc : owned.contains q = false := by
      rw [List.contains_eq_mem q owned]
      simp [absent]
    refine ⟨not_mem_outerOnly ?_, not_mem_outerOnly ?_, Or.inl absent⟩
    · intro hm
      obtain ⟨-, hp⟩ := List.mem_filter.mp hm
      have hown : owned.contains q = true := (Bool.and_eq_true_iff.mp hp).1
      rw [hc] at hown
      exact Bool.false_ne_true hown
    · intro hm
      exact absent (List.mem_filter.mp hm).1
  · obtain ⟨first, last, keep⟩ := opDrops_keeps q owned direct after live
    exact ⟨first, last, .inr keep⟩

mutual
/-- The complete cleanup traversal of a lowered expression leaves a live
slot out of every cleanup, when no explicit input operation already targets
it. This traversal includes indices, deferred getters and conditional operands. -/
theorem elabExpr_protects (ctx : Ctx) (q : Place) (top : Bool) (e : Expr) (after : List Place)
    (live : Protected q ctx.owned after) (clear : q ∉ inputExprSlots e) : q ∉ exprDrops (elabExpr ctx top e after).out := by
  match e with
  | .call f args =>
    obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned (directArgs ctx args (callModes ctx.prog f)) after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ (absent_diff_of_absent _ _ _ (absent_diff_of_absent _ _ _ first))
      (absent_diff_of_absent _ _ _ last)
      (elabOps_protects ctx q args _ [] (protected_union_left _ _ _ keep) clear _
        (copyDrops_excludes _ _ _ (absent_diff_of_absent _ _ _ first)))
  | .method p m args =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned
      (directOf ctx (.place p) (methodModes ctx.prog ctx.env p m args.length).1 ::
      directArgs ctx args (methodModes ctx.prog ctx.env p m args.length).2) after live
    simp only [elabExpr]
    apply opAt_keeps _ _ _ _ _ _ _ _ _ _ (absent_diff_of_absent _ _ _ (absent_diff_of_absent _ _ _ first)) (absent_diff_of_absent _ _ _ last)
    simp only [exprDrops, List.mem_append, not_or]
    exact ⟨(elabPlace_protects ctx q p _ false (protected_union_left _ _ _ keep) clear.1).1,
      elabOps_protects ctx q args _ [] (protected_union_left _ _ _ keep) clear.2 _
        (copyDrops_excludes _ _ _ (absent_diff_of_absent _ _ _ first))⟩
  | .binary op a b =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    simp only [elabExpr]
    split
    · let d := opDrops ctx.owned [(if isGetter ctx.prog a then locOperand ctx a true else directOf ctx a true),
          ((elabExpr ctx false b (union (union after (opKeep ctx b)) (literalReads ctx a))).uses, false)] after
      obtain ⟨first, last, keep⟩ : q ∉ d.1 ∧ q ∉ d.2.1 ∧ Protected q ctx.owned d.2.2 := opDrops_protects _ _ _ _ live
      have left := elabExpr_protects ctx q false a d.2.2 keep clear.1
      have prot := protected_union_left q after (opKeep ctx b) live
      have right := elabExpr_protects ctx q false b (union (union after (opKeep ctx b)) (literalReads ctx a))
        (protected_union_left q (union after (opKeep ctx b)) (literalReads ctx a) prot) clear.2
      apply withDropsOf_keeps _ _ _ _ _ first (by simp) last
      simp only [exprDrops, List.mem_append, not_or]
      constructor
      · exact left
      · let rb := elabExpr ctx false b (union (union after (opKeep ctx b)) (literalReads ctx a))
        let rest := diff (diff d.2.1 rb.dropped) rb.transferred
        change q ∉ exprDrops (if rest.isEmpty then rb.out else .withDrops (.withDrops rb.out [] [] []) [] [] rest)
        by_cases noDrop : rest.isEmpty = true
        · rw [ite_eq_left noDrop]; exact right
        · rw [ite_eq_right noDrop]
          simp only [exprDrops, List.append_nil, List.mem_append, not_or]
          exact ⟨right, absent_diff_of_absent _ _ _ (absent_diff_of_absent _ _ _ last)⟩
    · let byVal := fun e => ((refSlots ctx.prog ctx.sl ctx.env e).2.bind (seqCompare op)).isNone
      obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned (directArgs ctx [a,b] [byVal a,byVal b]) after live
      apply opAt_keeps _ _ _ _ _ _ _ _ _ _ first last
      simp only [exprDrops, List.mem_append, not_or]
      constructor
      · split
        · exact elabLate_protects ctx q a _ _ (protected_union_left _ _ _ keep) clear.1 [] (by simp)
        · exact elabExpr_protects ctx q false a _ (protected_union_left _ _ _ keep) clear.1
      · split
        · exact elabLate_protects ctx q b _ _ keep clear.2 [] (by simp)
        · exact elabExpr_protects ctx q false b _ (protected_union_left _ _ _ keep) clear.2
  | .unary op a =>
    obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned (directArgs ctx [a] [true]) after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabExpr_protects ctx q false a _ keep clear)
  | .list t es =>
    simp only [elabExpr]
    split
    · exact elabOps_protects ctx q es after [] live clear [] (by simp)
    · obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned (directArgs ctx es (es.map fun _ => true)) after live
      exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabOps_protects ctx q es _ [] keep clear [] (by simp))
  | .listInit t es =>
    obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned (directArgs ctx es []) after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabOps_protects ctx q es _ [] keep clear [] (by simp))
  | .copy p =>
    obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned [directOf ctx (.place p) false] after live
    simp only [elabExpr]
    exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabPlace_protects ctx q p _ false keep clear).1
  | .temp x val =>
    have cv : q ∉ inputExprSlots val := fun h => clear (List.mem_cons_of_mem _ h)
    simp only [elabExpr, exprDrops]; exact elabExpr_protects ctx q false val after live cv
  | .place p | .transfer p => simp only [elabExpr, exprDrops]; exact (elabPlace_protects ctx q p after false live clear).1
  | .int _ | .bool _ | .str _ | .withDrops .. => simpa only [elabExpr] using (existingExprEffects _ _ clear).1
termination_by structural e

theorem elabOps_protects (ctx : Ctx) (q : Place) (es : List Expr) (after held : List Place)
    (live : Protected q ctx.owned after) (clear : q ∉ inputOperandSlots es)
    (copies : List (List Place)) (safe : q ∉ copies.flatten) : q ∉ exprsDrops (elabOps ctx es after held copies).out := by
  match es with
  | [] => simp [elabOps, exprsDrops]
  | e :: rest =>
    simp only [inputOperandSlots, List.mem_append, not_or] at clear
    simp only [elabOps, exprsDrops, List.mem_append, not_or]
    have head : q ∉ copies.headD [] := by cases copies <;> simp_all
    have tail : q ∉ copies.tail.flatten := by cases copies <;> simp_all
    constructor
    · split
      · exact elabLate_protects ctx q e _ _ (protected_union_left _ _ _ live) clear.1 _ head
      · split
        · exact elabLate_protects ctx q e _ _ (protected_union_left _ _ _ live) clear.1 _ head
        · exact elabExpr_protects ctx q false e _ (protected_union_left _ _ _ (protected_union_left _ _ _ live)) clear.1
    · exact elabOps_protects ctx q rest after _ live clear.2 _ tail
termination_by structural es

theorem elabLate_protects (ctx : Ctx) (q : Place) (e : Expr) (after held : List Place)
    (live : Protected q ctx.owned after) (clear : q ∉ inputExprSlots e)
    (due : List Place) (safe : q ∉ due) : q ∉ exprDrops (elabLate ctx e after held due).out := by
  match e with
  | .call f args =>
    let early := diff due (placeUses ctx args)
    have live' : Protected q ctx.owned (diff after (due.filter (placeUses ctx args).contains)) := by
      haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
      apply live.imp_right
      simp [diff, safe]
    have absent : q ∉ early := absent_diff_of_absent _ _ _ safe
    obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned (directArgs ctx args (callModes ctx.prog f)) _ live'
    simp only [elabLate]
    apply opAt_keeps _ _ _ _ _ _ _ _ _ _ _ last
    · exact elabOps_protects ctx q args _ held keep clear _ (beforeFirst_excludes _ _ absent)
    · split
      · exact fun h => (List.mem_append.mp h).elim absent first
      · exact first
  | .temp x v =>
    simp only [inputExprSlots, List.mem_cons, not_or] at clear
    simp only [elabLate, exprDrops]
    exact elabLate_protects ctx q v after held live clear.2 due safe
  | .list t es =>
    simp only [elabLate]
    split
    · exact elabOps_protects ctx q es after held live clear _ (beforeFirst_excludes _ _ safe)
    · obtain ⟨first, last, keep⟩ := opDrops_protects q ctx.owned (directArgs ctx es (es.map fun _ => true)) after live
      exact opAt_keeps _ _ _ _ _ _ _ _ _ _ first last (elabOps_protects ctx q es _ held keep clear _ (beforeFirst_excludes _ _ safe))
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. => simpa only [elabLate] using (existingExprEffects _ _ clear).1
termination_by structural e

/-- The drops a place read's single wrapper adds are the slots whose last
use it is. -/
theorem exprDrops_withDropsOf (e : Expr) (pre : List Place) :
    exprDrops (withDropsOf e pre [] []) = exprDrops e ++ pre := by
  by_cases h : pre.isEmpty = true
  · rw [withDropsOf_empty (List.isEmpty_iff.mp h), List.isEmpty_iff.mp h]
    simp
  · rw [withDropsOf_nonempty (by rw [List.isEmpty_eq_false_iff]; simpa using h)]
    simp [exprDrops]

/-- A slot in the wrapped index of a place is one whose last use the read
is, one of the read's own drops, or one released after the index. -/
theorem mem_exprDrops_indexExpr {q : Place} (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool)
    (i : Expr) (due : List Place) (defer : Bool) :
    q ∈ exprDrops (indexExpr ctx e keep b i due defer) →
      q ∈ indexEarly ctx e i keep b ∨ q ∈ exprDrops i ∨ q ∈ due := by
  cases defer with
  | true =>
    simp only [indexExpr, ite_true]
    rw [exprDrops_withDropsOf]
    intro h
    rcases List.mem_append.mp h with h | h
    · exact .inr (.inl h)
    · exact .inl h
  | false =>
    simp only [indexExpr, Bool.false_eq_true, ite_false]
    by_cases cond : ((indexEarly ctx e i keep b).isEmpty && !due.isEmpty) = true
    · rw [ite_eq_left cond]
      simp only [exprDrops, List.append_nil]
      intro h
      rcases List.mem_append.mp h with h | h
      · rw [exprDrops_withDropsOf] at h
        rcases List.mem_append.mp h with h | h
        · exact .inr (.inl h)
        · exact .inl h
      · exact .inr (.inr h)
    · rw [ite_eq_right cond, exprDrops_withDropsOf]
      intro h
      rcases List.mem_append.mp h with h | h
      · exact .inr (.inl h)
      · exact .inl h

/-- The drops inside the wrapped index of a place are the read's own, the
slots whose last use it is, and those released after it. -/
theorem exprDrops_indexExpr (q : Place) (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool)
    (i : Expr) (due : List Place) (defer : Bool) (hd : q ∉ exprDrops i) (he : q ∉ indexEarly ctx e i keep b)
    (hdu : q ∉ due) : q ∉ exprDrops (indexExpr ctx e keep b i due defer) := by
  intro hm
  rcases mem_exprDrops_indexExpr ctx e keep b i due defer hm with h | h | h
  · exact he h
  · exact hd h
  · exact hdu h

/-- A live input slot is absent both from a lowered subscript and from the
cleanup retained for the store when the integer index loads late. -/
theorem elabPlace_protects (ctx : Ctx) (q : Place) (p : Place) (after : List Place) (defer : Bool)
    (live : Protected q ctx.owned after) (clear : q ∉ inputPlaceSlots p) :
    q ∉ placeDrops (elabPlace ctx p after defer).1 ∧ q ∉ (elabPlace ctx p after defer).2 := by
  match p with
  | .var _ => simp [elabPlace, placeDrops]
  | .field a f | .transferred a => simp [elabPlace, placeDrops, (elabPlace_protects ctx q a after false live clear).1]
  | .index a e =>
    simp only [inputPlaceSlots, List.mem_append, not_or] at clear
    let keep := union after (ctx.sl.of a)
    have liveKeep : Protected q ctx.owned keep := protected_union_left _ _ _ live
    have base := (elabPlace_protects ctx q a (union keep (uses ctx.sl e)) false (protected_union_left _ _ _ liveKeep) clear.1).1
    let owned := union ctx.owned (tempsIn e).reverse
    have temps : q ∉ (tempsIn e).reverse := by simpa using (existingExprEffects _ _ clear.2).2
    have h : Protected q owned keep := by
      rcases liveKeep with absent | later
      · haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
        have clean : q ∉ tempsIn e := by simpa using temps
        exact .inl (by simp [owned, union, absent, clean])
      · exact .inr later
    have index := elabExpr_protects { ctx with owned, indexOwned := true } q true e keep h clear.2
    have due := absent_diff_of_absent q _ (elabExpr { ctx with owned, indexOwned := true } true e keep).dropped temps
    have early : q ∉ indexEarly ctx e (elabExpr { ctx with owned, indexOwned := true } true e keep).out keep true := by
      unfold indexEarly
      split
      · intro hm
        obtain ⟨howned, hpred⟩ := List.mem_filter.mp (mem_of_mem_outerOnly hm)
        rcases h with absent | present
        · exact absent (List.mem_append_left _ howned)
        · simp [present] at hpred
      · simp
    have inside := exprDrops_indexExpr q ctx e keep true _ _ defer index early due
    simp only [elabPlace]
    split
    · exact ⟨by simp only [placeDrops, List.mem_append, not_or]; exact ⟨base, inside⟩, due⟩
    · exact ⟨by simp only [placeDrops, List.mem_append, not_or]; exact ⟨base, inside⟩, by simp⟩
termination_by structural p
end

theorem elabExpr_keeps (ctx : Ctx) (q : Place) (top : Bool) (e : Expr) (after : List Place)
    (live : after.contains q = true) (clear : q ∉ inputExprSlots e) : q ∉ exprDrops (elabExpr ctx top e after).out :=
  elabExpr_protects ctx q top e after (.inr live) clear

theorem elabOps_keeps (ctx : Ctx) (q : Place) (es : List Expr) (after held : List Place)
    (live : after.contains q = true) (clear : q ∉ inputOperandSlots es) : q ∉ exprsDrops (elabOps ctx es after held).out :=
  elabOps_protects ctx q es after held (.inr live) clear [] (by simp)

theorem elabLate_keeps (ctx : Ctx) (q : Place) (e : Expr) (after held : List Place)
    (live : after.contains q = true) (clear : q ∉ inputExprSlots e) : q ∉ exprDrops (elabLate ctx e after held).out :=
  elabLate_protects ctx q e after held (.inr live) clear [] (by simp)

theorem elabPlace_keeps (ctx : Ctx) (q : Place) (p : Place) (after : List Place) (defer : Bool)
    (live : after.contains q = true) (clear : q ∉ inputPlaceSlots p) :
    q ∉ placeDrops (elabPlace ctx p after defer).1 ∧ q ∉ (elabPlace ctx p after defer).2 :=
  elabPlace_protects ctx q p after defer (.inr live) clear

/-- Naming temporaries and elaborating a source expression produces no cleanup
target equal to a source place in its live list. Storage dependencies use
the canonical slots supplied by the elaborator. -/
theorem sourceExpr_keeps_live_slot (ctx : Ctx) (q : Place) (ordinary : q.sourceSyntax = true) (acc : Temps) (top : Bool)
    (e : Expr) (source : e.sourceSyntax = true) (after : List Place) (live : after.contains q = true) :
    q ∉ exprDrops (elabExpr ctx top (tempExpr ctx.prog ctx.env acc e).1 after).out := by
  apply elabExpr_keeps _ _ _ _ _ live
  exact tempExpr_keeps_source_slot _ _ _ ordinary _ _ (by simp [sourceExprSlots_empty e source])

end MojoGrimoire.Check.ExpressionLiveness
