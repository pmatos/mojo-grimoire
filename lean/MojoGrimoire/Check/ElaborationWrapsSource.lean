import MojoGrimoire.Check.ElaborationWrapsElab
import MojoGrimoire.Elab.Source

/-!
Both passes of elaboration together wrap a source expression. A source
expression holds no release, and the first pass, which names the
temporaries that a returned reference may point into, adds none. So the
second pass gives a wrapping (`Wraps`) of what the first gives.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab

mutual
/-- Source syntax holds no `withDrops`. -/
theorem source_dropFree (e : Expr) (source : e.sourceSyntax = true) : exprDropFree e = true := by
  match e with
  | .int _ | .bool _ | .str _ => rfl
  | .place p | .transfer p | .copy p =>
    simp only [Expr.sourceSyntax] at source
    simp only [exprDropFree]; exact sourcePlace_dropFree p source
  | .call _ args =>
    simp only [Expr.sourceSyntax,Bool.and_eq_true] at source
    simp only [exprDropFree]; exact sourceList_dropFree args source.2
  | .list _ args | .listInit _ args =>
    simp only [Expr.sourceSyntax,Bool.and_eq_true] at source
    simp only [exprDropFree]; exact sourceList_dropFree args source.2
  | .method p _ args =>
    simp only [Expr.sourceSyntax,Bool.and_eq_true] at source
    simp only [exprDropFree,Bool.and_eq_true]
    exact ⟨sourcePlace_dropFree p source.1.1,sourceList_dropFree args source.2⟩
  | .unary _ a =>
    simp only [Expr.sourceSyntax] at source
    simp only [exprDropFree]; exact source_dropFree a source
  | .binary _ a b =>
    simp only [Expr.sourceSyntax,Bool.and_eq_true] at source
    simp only [exprDropFree,Bool.and_eq_true]
    exact ⟨source_dropFree a source.1,source_dropFree b source.2⟩
  | .funRef _ => rfl
  | .callValue _ c args =>
    simp only [Expr.sourceSyntax,Bool.and_eq_true] at source
    simp only [exprDropFree,Bool.and_eq_true]
    exact ⟨source_dropFree c source.1.2,sourceList_dropFree args source.2⟩
  | .temp .. | .withDrops .. => simp [Expr.sourceSyntax] at source
termination_by structural e

/-- Source operands hold no `withDrops`. -/
theorem sourceList_dropFree (es : List Expr) (source : sourceOperands es = true) : listDropFree es = true := by
  match es with
  | [] => rfl
  | e :: rest =>
    simp only [sourceOperands,Bool.and_eq_true] at source
    simp only [listDropFree,Bool.and_eq_true]
    exact ⟨source_dropFree e source.1,sourceList_dropFree rest source.2⟩
termination_by structural es

/-- A source place holds no `withDrops`. -/
theorem sourcePlace_dropFree (p : Place) (source : p.sourceSyntax = true) : placeDropFree p = true := by
  match p with
  | .var _ => rfl
  | .field q _ =>
    simp only [Place.sourceSyntax,Bool.and_eq_true] at source
    simp only [placeDropFree]; exact sourcePlace_dropFree q source.1
  | .transferred q =>
    simp only [Place.sourceSyntax] at source
    simp only [placeDropFree]; exact sourcePlace_dropFree q source
  | .index q i =>
    simp only [Place.sourceSyntax,Bool.and_eq_true] at source
    simp only [placeDropFree,Bool.and_eq_true]
    exact ⟨sourcePlace_dropFree q source.1,source_dropFree i source.2⟩
termination_by structural p
end

/-- Naming a temporary adds no `withDrops`. -/
theorem wrapTemp_dropFree (prog : Program) (env : TyEnv) (o : Option Ty) (a a' : Expr) (acc : Temps)
    (free : exprDropFree a' = true) : exprDropFree (wrapTemp prog env o a a' acc).1 = true := by
  unfold wrapTemp
  split
  · split
    · simpa [exprDropFree] using free
    · exact free
  · exact free

/-- Naming the hidden variables of the subscripts read late adds no
`withDrops`. -/
theorem wrapLateGetters_dropFree (prog : Program) (env : TyEnv) (ps : List (Option Ty)) :
    ∀ (acc : Temps) (es es' : List Expr), es.length = es'.length → listDropFree es' = true →
      listDropFree (wrapLateGetters prog env ps acc es es').1 = true
  | acc, [], [], _, _ => by simp [wrapLateGetters, listDropFree]
  | acc, [], _ :: _, same, _ => by simp at same
  | acc, _ :: _, [], same, _ => by simp at same
  | acc, a :: as, e' :: es', same, free => by
    simp only [listDropFree, Bool.and_eq_true] at free
    simp only [wrapLateGetters]
    split
    · simp only [listDropFree, Bool.and_eq_true]
      exact ⟨wrapTemp_dropFree prog env _ a _ _ free.1,
        wrapLateGetters_dropFree prog env ps.tail _ as es' (by simpa using same) free.2⟩
    · simp only [listDropFree, Bool.and_eq_true]
      exact ⟨free.1, wrapLateGetters_dropFree prog env ps.tail acc as es' (by simpa using same) free.2⟩

mutual
/-- The first pass of elaboration, which names temporaries, adds no
`withDrops`. -/
theorem tempExpr_dropFree (prog : Program) (env : TyEnv) (acc : Temps) (e : Expr)
    (free : exprDropFree e = true) : exprDropFree (tempExpr prog env acc e).1 = true := by
  match e with
  | .call _ args =>
    simp only [exprDropFree] at free
    simp only [tempExpr,exprDropFree]
    exact wrapLateGetters_dropFree prog env _ _ args _ (tempArgs_length prog env _ acc args).symm
      (tempArgs_dropFree prog env _ acc args free)
  | .list _ args | .listInit _ args =>
    simp only [exprDropFree] at free
    simp only [tempExpr,exprDropFree]; exact tempArgs_dropFree prog env _ acc args free
  | .method p _ args =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    simp only [tempExpr,exprDropFree,Bool.and_eq_true]
    exact ⟨tempPlace_dropFree prog env acc p free.1,
      wrapLateGetters_dropFree prog env _ _ args _ (tempArgs_length prog env _ _ args).symm
        (tempArgs_dropFree prog env _ _ args free.2)⟩
  | .unary _ a | .temp _ a =>
    simp only [exprDropFree] at free
    simp only [tempExpr,exprDropFree]; exact tempExpr_dropFree prog env acc a free
  | .binary _ a b =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    simp only [tempExpr,exprDropFree,Bool.and_eq_true]
    exact ⟨tempExpr_dropFree prog env acc a free.1,tempExpr_dropFree prog env _ b free.2⟩
  | .place p | .transfer p | .copy p =>
    simp only [exprDropFree] at free
    simp only [tempExpr,exprDropFree]; exact tempPlace_dropFree prog env acc p free
  | .int _ | .bool _ | .str _ | .funRef _ => simp [tempExpr,exprDropFree]
  | .callValue _ c args =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    simp only [tempExpr,exprDropFree,Bool.and_eq_true]
    exact ⟨tempExpr_dropFree prog env acc c free.1,
      wrapLateGetters_dropFree prog env _ _ args _ (tempArgs_length prog env _ _ args).symm
        (tempArgs_dropFree prog env _ _ args free.2)⟩
  | .withDrops .. => simp [exprDropFree] at free
termination_by structural e

/-- Naming the temporaries of a place adds no `withDrops`. -/
theorem tempPlace_dropFree (prog : Program) (env : TyEnv) (acc : Temps) (p : Place)
    (free : placeDropFree p = true) : placeDropFree (tempPlace prog env acc p).1 = true := by
  match p with
  | .var _ => rfl
  | .field q _ | .transferred q =>
    simp only [placeDropFree] at free
    simp only [tempPlace,placeDropFree]; exact tempPlace_dropFree prog env acc q free
  | .index q i =>
    simp only [placeDropFree,Bool.and_eq_true] at free
    simp only [tempPlace,placeDropFree,Bool.and_eq_true]
    exact ⟨tempPlace_dropFree prog env acc q free.1,tempExpr_dropFree prog env _ i free.2⟩
termination_by structural p

/-- Naming the temporaries of arguments adds no `withDrops`. -/
theorem tempArgs_dropFree (prog : Program) (env : TyEnv) (ps : List (Option Ty)) (acc : Temps)
    (es : List Expr) (free : listDropFree es = true) : listDropFree (MojoGrimoire.Elab.tempArgs prog env ps acc es).1 = true := by
  match es with
  | [] => rfl
  | a :: rest =>
    simp only [listDropFree,Bool.and_eq_true] at free
    simp only [MojoGrimoire.Elab.tempArgs]
    split
    · simp only [listDropFree,Bool.and_eq_true]
      exact ⟨tempExpr_dropFree prog env acc a free.1,
        tempArgs_dropFree prog env _ _ rest free.2⟩
    · simp only [listDropFree,Bool.and_eq_true]
      exact ⟨wrapTemp_dropFree prog env _ a _ _ (tempExpr_dropFree prog env acc a free.1),
        tempArgs_dropFree prog env _ _ rest free.2⟩
termination_by structural es
end

/-- Both passes of elaboration: the second wraps what the first gives for
a source expression. -/
theorem elaborated_wraps (prog : Program) (env : TyEnv) (acc : Temps) (ctx : Ctx) (top : Bool) (e : Expr)
    (after : List Place) (source : e.sourceSyntax = true) :
    Wraps (tempExpr prog env acc e).1 (elabExpr ctx top (tempExpr prog env acc e).1 after).out :=
  elabExpr_wraps ctx top _ after (tempExpr_dropFree prog env acc e (source_dropFree e source))

end MojoGrimoire.Check.TypeCleanup
