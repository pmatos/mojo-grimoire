import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.Source

/-!
The input to lifetime elaboration may already contain generated temporary
fills. This module identifies the slots named by those fills or by explicit
destructions, including ones nested in subscript operands. Original source
syntax names none. Naming temporaries introduces only generated cell names.
-/

namespace MojoGrimoire.Check.ExpressionLiveness

open MojoGrimoire.Core MojoGrimoire.Elab

mutual
/-- Slots named by explicit fills or destructions in a place, including its indices. -/
def inputPlaceSlots : Place → List Place
  | .var _ => []
  | .field a _ | .transferred a => inputPlaceSlots a
  | .index a e => inputPlaceSlots a ++ inputExprSlots e

/-- The input expression's explicit ownership targets at every depth. -/
def inputExprSlots : Expr → List Place
  | .int _ | .bool _ | .str _ => []
  | .copy a | .transfer a | .place a => inputPlaceSlots a
  | .temp x e => .var x :: inputExprSlots e
  | .withDrops e pre early post => inputExprSlots e ++ pre ++ early ++ post
  | .unary _ a => inputExprSlots a
  | .binary _ a b => inputExprSlots a ++ inputExprSlots b
  | .call _ es | .list _ es | .listInit _ es => inputOperandSlots es
  | .method a _ es => inputPlaceSlots a ++ inputOperandSlots es
  | .funRef _ => []
  | .callValue _ c es => inputExprSlots c ++ inputOperandSlots es

/-- The explicit targets of an input operand sequence. -/
def inputOperandSlots : List Expr → List Place
  | [] => []
  | e :: es => inputExprSlots e ++ inputOperandSlots es
end

mutual
/-- Existing cleanup targets and any temporary cell filled by an index belong
to the input ownership targets. -/
theorem existingPlaceEffects (q a : Place) (h : q ∉ inputPlaceSlots a) : q ∉ placeDrops a := by
  match a with
  | .var _ => simp [placeDrops]
  | .field a _ | .transferred a => exact existingPlaceEffects q a h
  | .index a e =>
    simp only [inputPlaceSlots, List.mem_append, not_or] at h
    simpa only [placeDrops, List.mem_append, not_or] using And.intro (existingPlaceEffects q a h.1) (existingExprEffects q e h.2).1
termination_by structural a

theorem existingExprEffects (q : Place) (e : Expr) (h : q ∉ inputExprSlots e) : q ∉ exprDrops e ∧ q ∉ tempsIn e := by
  match e with
  | .int _ | .bool _ | .str _ => simp [exprDrops, tempsIn]
  | .copy a | .place a | .transfer a => exact ⟨existingPlaceEffects q a h, by simp [tempsIn]⟩
  | .unary _ a => exact existingExprEffects q a h
  | .temp x a =>
    simp only [inputExprSlots, List.mem_cons, not_or] at h
    have ih := existingExprEffects q a h.2
    simp [exprDrops, tempsIn, ih.1, ih.2, h.1]
  | .withDrops a pre early post =>
    simp only [inputExprSlots, List.mem_append, not_or] at h
    have ih := existingExprEffects q a h.1.1.1
    simp only [exprDrops, tempsIn, List.mem_append, not_or]
    exact ⟨⟨⟨⟨ih.1,h.1.1.2⟩,h.1.2⟩,h.2⟩,ih.2⟩
  | .binary _ a b =>
    simp only [inputExprSlots, List.mem_append, not_or] at h
    obtain ⟨ad,atmp⟩ := existingExprEffects q a h.1
    obtain ⟨bd,btmp⟩ := existingExprEffects q b h.2
    simp [exprDrops, tempsIn, ad, atmp, bd, btmp]
  | .call _ es | .list _ es | .listInit _ es => exact existingOperandEffects q es h
  | .method a _ es =>
    simp only [inputExprSlots, List.mem_append, not_or] at h
    obtain ⟨ad, atmp⟩ := existingOperandEffects q es h.2
    simp [exprDrops, tempsIn, existingPlaceEffects q a h.1, ad, atmp]
  | .funRef _ => simp [exprDrops, tempsIn]
  | .callValue _ c es =>
    simp only [inputExprSlots, List.mem_append, not_or] at h
    obtain ⟨cd, ctmp⟩ := existingExprEffects q c h.1
    obtain ⟨ad, atmp⟩ := existingOperandEffects q es h.2
    simp [exprDrops, tempsIn, cd, ctmp, ad, atmp]
termination_by structural e

theorem existingOperandEffects (q : Place) (es : List Expr) (h : q ∉ inputOperandSlots es) : q ∉ exprsDrops es ∧ q ∉ tempsList es := by
  match es with
  | [] => simp [exprsDrops, tempsList]
  | e :: es =>
    simp only [inputOperandSlots, List.mem_append, not_or] at h
    obtain ⟨ed,et⟩ := existingExprEffects q e h.1
    obtain ⟨ds,ts⟩ := existingOperandEffects q es h.2
    simp [exprsDrops, tempsList, ed, et, ds, ts]
termination_by structural es
end

mutual
/-- Source syntax has no pre-existing explicit ownership target. -/
theorem sourcePlaceSlots_empty (a : Place) (h : a.sourceSyntax = true) : inputPlaceSlots a = [] := by
  match a with
  | .var _ => rfl
  | .transferred a => exact sourcePlaceSlots_empty a h
  | .field a f => simp only [Place.sourceSyntax, Bool.and_eq_true] at h; exact sourcePlaceSlots_empty a h.1
  | .index a e =>
    simp only [Place.sourceSyntax, Bool.and_eq_true] at h
    simp [inputPlaceSlots, sourcePlaceSlots_empty a h.1, sourceExprSlots_empty e h.2]
termination_by structural a

theorem sourceExprSlots_empty (e : Expr) (h : e.sourceSyntax = true) : inputExprSlots e = [] := by
  match e with
  | .int _ | .bool _ | .str _ | .funRef _ => rfl
  | .temp .. | .withDrops .. => cases h
  | .place a | .transfer a | .copy a => exact sourcePlaceSlots_empty a h
  | .unary _ a => exact sourceExprSlots_empty a h
  | .binary _ a b =>
    simp only [Expr.sourceSyntax, Bool.and_eq_true] at h
    simp [inputExprSlots, sourceExprSlots_empty a h.1, sourceExprSlots_empty b h.2]
  | .call _ es | .list _ es | .listInit _ es =>
    simp only [Expr.sourceSyntax, Bool.and_eq_true] at h; exact sourceOperandSlots_empty es h.2
  | .method a _ es =>
    simp only [Expr.sourceSyntax, Bool.and_eq_true] at h
    simp [inputExprSlots, sourcePlaceSlots_empty a h.1.1, sourceOperandSlots_empty es h.2]
  | .callValue _ c es =>
    simp only [Expr.sourceSyntax, Bool.and_eq_true] at h
    simp [inputExprSlots, sourceExprSlots_empty c h.1.2, sourceOperandSlots_empty es h.2]
termination_by structural e

theorem sourceOperandSlots_empty (es : List Expr) (h : sourceOperands es = true) : inputOperandSlots es = [] := by
  match es with
  | [] => rfl
  | e :: es =>
    simp only [sourceOperands, Bool.and_eq_true] at h
    simp [inputOperandSlots, sourceExprSlots_empty e h.1, sourceOperandSlots_empty es h.2]
termination_by structural es
end

theorem sourcePlace_ne_tempName (q : Place) (ordinary : q.sourceSyntax = true) (k : Nat) : q ≠ .var (tempName k) := by
  intro h
  subst q
  simp [Place.sourceSyntax, isTempName_tempName] at ordinary

theorem wrapTemp_keeps_slot (p : Program) (env : TyEnv) (q : Place) (fresh : ∀ k, q ≠ .var (tempName k))
    (o : Option Ty) (a a' : Expr) (acc : Temps) (h : q ∉ inputExprSlots a') : q ∉ inputExprSlots (wrapTemp p env o a a' acc).1 := by
  cases o with
  | none => exact h
  | some t =>
    simp only [wrapTemp]
    split
    · simp [inputExprSlots, fresh acc.1, h]
    · exact h

theorem wrapLateGetters_keeps_slot (p : Program) (env : TyEnv) (q : Place)
    (fresh : ∀ k, q ≠ .var (tempName k)) (ps : List (Option Ty)) :
    ∀ (acc : Temps) (es es' : List Expr), es.length = es'.length →
      q ∉ inputOperandSlots es' → q ∉ inputOperandSlots (wrapLateGetters p env ps acc es es').1
  | acc, [], [], _, _ => by simp [wrapLateGetters, inputOperandSlots]
  | acc, [], _ :: _, same, _ => by simp at same
  | acc, _ :: _, [], same, _ => by simp at same
  | acc, a :: as, e' :: es', same, clear => by
    simp only [inputOperandSlots, List.mem_append, not_or] at clear
    simp only [wrapLateGetters]
    split
    · simp only [inputOperandSlots, List.mem_append, not_or]
      exact ⟨wrapTemp_keeps_slot p env q fresh _ a _ _ clear.1,
        wrapLateGetters_keeps_slot p env q fresh ps.tail _ as es' (by simpa using same) clear.2⟩
    · simp only [inputOperandSlots, List.mem_append, not_or]
      exact ⟨clear.1,
        wrapLateGetters_keeps_slot p env q fresh ps.tail acc as es' (by simpa using same) clear.2⟩

mutual
/-- Temporary naming preserves absence of an ordinary source slot from the
explicit ownership targets. New cells have generated names. -/
theorem tempExpr_keeps_slot (p : Program) (env : TyEnv) (q : Place) (fresh : ∀ k, q ≠ .var (tempName k)) (acc : Temps)
    (e : Expr) (clear : q ∉ inputExprSlots e) : q ∉ inputExprSlots (tempExpr p env acc e).1 := by
  match e with
  | .int _ | .bool _ | .str _ => simp [tempExpr, inputExprSlots]
  | .place a | .copy a | .transfer a => exact tempPlace_keeps_slot p env q fresh acc a clear
  | .unary _ a => exact tempExpr_keeps_slot p env q fresh acc a clear
  | .temp x a =>
    simp only [inputExprSlots, List.mem_cons, not_or] at clear
    simpa only [tempExpr, inputExprSlots, List.mem_cons, not_or] using And.intro clear.1 (tempExpr_keeps_slot p env q fresh acc a clear.2)
  | .withDrops a pre early post =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    simpa only [tempExpr, inputExprSlots, List.mem_append, not_or] using
      And.intro (And.intro (And.intro (tempExpr_keeps_slot p env q fresh acc a clear.1.1.1) clear.1.1.2) clear.1.2) clear.2
  | .binary _ a b =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    simp only [tempExpr, inputExprSlots, List.mem_append, not_or]
    exact ⟨tempExpr_keeps_slot p env q fresh acc a clear.1, tempExpr_keeps_slot p env q fresh _ b clear.2⟩
  | .call _ es =>
    simp only [tempExpr, inputExprSlots]
    exact wrapLateGetters_keeps_slot p env q fresh _ _ es _ (tempArgs_length p env _ acc es).symm
      (tempArgs_keeps_slot p env q fresh _ acc es clear)
  | .list _ es | .listInit _ es =>
    simp only [tempExpr, inputExprSlots]; exact tempArgs_keeps_slot p env q fresh _ acc es clear
  | .method a _ es =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    simp only [tempExpr, inputExprSlots, List.mem_append, not_or]
    exact ⟨tempPlace_keeps_slot p env q fresh acc a clear.1,
      wrapLateGetters_keeps_slot p env q fresh _ _ es _ (tempArgs_length p env _ _ es).symm
        (tempArgs_keeps_slot p env q fresh _ _ es clear.2)⟩
  | .funRef _ => simp [tempExpr, inputExprSlots]
  | .callValue _ c es =>
    simp only [inputExprSlots, List.mem_append, not_or] at clear
    simp only [tempExpr, inputExprSlots, List.mem_append, not_or]
    exact ⟨tempExpr_keeps_slot p env q fresh acc c clear.1,
      wrapLateGetters_keeps_slot p env q fresh _ _ es _ (tempArgs_length p env _ _ es).symm
        (tempArgs_keeps_slot p env q fresh _ _ es clear.2)⟩
termination_by structural e

theorem tempPlace_keeps_slot (p : Program) (env : TyEnv) (q : Place) (fresh : ∀ k, q ≠ .var (tempName k)) (acc : Temps)
    (a : Place) (clear : q ∉ inputPlaceSlots a) : q ∉ inputPlaceSlots (tempPlace p env acc a).1 := by
  match a with
  | .var _ => simp [tempPlace, inputPlaceSlots]
  | .field a _ | .transferred a => exact tempPlace_keeps_slot p env q fresh acc a clear
  | .index a e =>
    simp only [inputPlaceSlots, List.mem_append, not_or] at clear
    simp only [tempPlace, inputPlaceSlots, List.mem_append, not_or]
    exact ⟨tempPlace_keeps_slot p env q fresh acc a clear.1, tempExpr_keeps_slot p env q fresh _ e clear.2⟩
termination_by structural a

theorem tempArgs_keeps_slot (p : Program) (env : TyEnv) (q : Place) (fresh : ∀ k, q ≠ .var (tempName k)) (ps : List (Option Ty))
    (acc : Temps) (es : List Expr) (clear : q ∉ inputOperandSlots es) : q ∉ inputOperandSlots (MojoGrimoire.Elab.tempArgs p env ps acc es).1 := by
  match es with
  | [] => simp [MojoGrimoire.Elab.tempArgs, inputOperandSlots]
  | e :: rest =>
    simp only [inputOperandSlots, List.mem_append, not_or] at clear
    simp only [MojoGrimoire.Elab.tempArgs]
    split
    · simp only [inputOperandSlots, List.mem_append, not_or]
      exact ⟨tempExpr_keeps_slot p env q fresh acc e clear.1,
        tempArgs_keeps_slot p env q fresh _ _ rest clear.2⟩
    · simp only [inputOperandSlots, List.mem_append, not_or]
      exact ⟨wrapTemp_keeps_slot p env q fresh _ _ _ _
        (tempExpr_keeps_slot p env q fresh acc e clear.1),
        tempArgs_keeps_slot p env q fresh _ _ rest clear.2⟩
termination_by structural es
end

theorem wrapTemp_keeps_source_slot (p : Program) (env : TyEnv) (q : Place) (ordinary : q.sourceSyntax = true)
    (o : Option Ty) (a a' : Expr) (acc : Temps) (h : q ∉ inputExprSlots a') : q ∉ inputExprSlots (wrapTemp p env o a a' acc).1 :=
  wrapTemp_keeps_slot p env q (sourcePlace_ne_tempName q ordinary) o a a' acc h

theorem tempExpr_keeps_source_slot (p : Program) (env : TyEnv) (q : Place) (ordinary : q.sourceSyntax = true) (acc : Temps)
    (e : Expr) (clear : q ∉ inputExprSlots e) : q ∉ inputExprSlots (tempExpr p env acc e).1 :=
  tempExpr_keeps_slot p env q (sourcePlace_ne_tempName q ordinary) acc e clear

theorem tempPlace_keeps_source_slot (p : Program) (env : TyEnv) (q : Place) (ordinary : q.sourceSyntax = true) (acc : Temps)
    (a : Place) (clear : q ∉ inputPlaceSlots a) : q ∉ inputPlaceSlots (tempPlace p env acc a).1 :=
  tempPlace_keeps_slot p env q (sourcePlace_ne_tempName q ordinary) acc a clear

theorem tempArgs_keeps_source_slot (p : Program) (env : TyEnv) (q : Place) (ordinary : q.sourceSyntax = true) (ps : List (Option Ty))
    (acc : Temps) (es : List Expr) (clear : q ∉ inputOperandSlots es) : q ∉ inputOperandSlots (MojoGrimoire.Elab.tempArgs p env ps acc es).1 :=
  tempArgs_keeps_slot p env q (sourcePlace_ne_tempName q ordinary) ps acc es clear

end MojoGrimoire.Check.ExpressionLiveness
