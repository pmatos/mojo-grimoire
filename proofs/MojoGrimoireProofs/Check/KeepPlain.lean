import MojoGrimoireProofs.Check.KeepProbes

/-!
The plain operands: literals, places of variables, fields and elements,
calls, and unary and binary operations of them. They hold no transfer, no
string, no temporary and no destruction that elaboration adds, so a call
of them consumes nothing and loads no getter's cleanup. Every scalar
operand of the soundness fragments is plain.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core

mutual
/-- A place of a variable, its fields and its elements at plain indices. -/
def plainPlace : Place → Bool
  | .var _ => true
  | .deref .. => false
  | .field p _ => plainPlace p
  | .index p i => plainPlace p && plainExpr i
  | .transferred _ => false

/-- A literal, a plain place, a call with plain arguments, or a unary or
binary operation on plain operands. -/
def plainExpr : Expr → Bool
  | .int _ | .bool _ => true
  | .place p => plainPlace p
  | .call _ args => plainArgs args
  | .unary _ a => plainExpr a
  | .binary _ a b => plainExpr a && plainExpr b
  | _ => false

/-- Plain arguments. -/
def plainArgs : List Expr → Bool
  | [] => true
  | e :: es => plainExpr e && plainArgs es
end

theorem plainArgs_iff (es : List Expr) : plainArgs es = true ↔ ∀ e ∈ es, plainExpr e = true := by
  induction es with
  | nil => simp [plainArgs]
  | cons e es ih => simp [plainArgs, ih]

mutual
theorem plainPlace_drops : (p : Place) → plainPlace p = true → placeDrops p = []
  | .var _, _ => rfl
  | .field p _, h => by
    simp only [plainPlace] at h
    simp only [placeDrops, plainPlace_drops p h]
  | .index p i, h => by
    simp only [plainPlace, Bool.and_eq_true] at h
    simp only [placeDrops, plainPlace_drops p h.1, plainExpr_drops i h.2, List.append_nil]
  | .deref .., h | .transferred _, h => by simp [plainPlace] at h

theorem plainExpr_drops : (e : Expr) → plainExpr e = true → exprDrops e = []
  | .int _, _ | .bool _, _ => by simp [exprDrops]
  | .place p, h => by simp only [plainExpr] at h; simp only [exprDrops, plainPlace_drops p h]
  | .call _ args, h => by
    simp only [plainExpr] at h; simp only [exprDrops, plainArgs_drops args h]
  | .unary _ a, h => by simp only [plainExpr] at h; simp only [exprDrops, plainExpr_drops a h]
  | .binary _ a b, h => by
    simp only [plainExpr, Bool.and_eq_true] at h
    simp only [exprDrops, plainExpr_drops a h.1, plainExpr_drops b h.2, List.append_nil]
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .num _, h | .funRef _, h | .callValue .., h => by simp [plainExpr] at h

theorem plainArgs_drops : (es : List Expr) → plainArgs es = true → exprsDrops es = []
  | [], _ => rfl
  | e :: es, h => by
    simp only [plainArgs, Bool.and_eq_true] at h
    simp only [exprsDrops, plainExpr_drops e h.1, plainArgs_drops es h.2, List.append_nil]
end

mutual
theorem plainExpr_clean (prog : Program) : (e : Expr) → plainExpr e = true →
    getterHasCleanup prog e = false
  | .call _ args, h => by
    simp only [plainExpr] at h
    simp [getterHasCleanup, plainArgs_clean prog args h]
  | .int _, _ | .bool _, _ | .place _, _ | .unary .., _ | .binary .., _ => by simp [getterHasCleanup]
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .num _, h | .funRef _, h | .callValue .., h => by simp [plainExpr] at h

theorem plainArgs_clean (prog : Program) : (es : List Expr) → plainArgs es = true →
    gettersHaveCleanup prog es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [plainArgs, Bool.and_eq_true] at h
    simp [gettersHaveCleanup, plainExpr_clean prog e h.1, plainArgs_clean prog es h.2]
end

theorem plainExpr_noTransfer {e : Expr} (h : plainExpr e = true) (p : Place) : e ≠ .transfer p := by
  rintro rfl; simp [plainExpr] at h

theorem plainExpr_noDrops {e : Expr} (h : plainExpr e = true) (inner : Expr) (pre early post : List Place) :
    e ≠ .withDrops inner pre early post := by
  rintro rfl; simp [plainExpr] at h

theorem plainArgs_consumed (ps : List Param) {args : List Expr} (h : plainArgs args = true) :
    consumedArgs ps args = [] :=
  consumedArgs_of_noTransfer ps args fun a mem => plainExpr_noTransfer ((plainArgs_iff args).mp h a mem)

theorem plainArgs_literalDrops (prog : Program) {args : List Expr} (h : plainArgs args = true) :
    args.forM (checkArgLiteralDrops prog) = pure () :=
  forM_checkArgLiteralDrops_other prog args fun e mem =>
    plainExpr_noDrops ((plainArgs_iff args).mp h e mem)

theorem plainExpr_argChecked (load : ArgLoad) {e : Expr} (h : plainExpr e = true) : argChecked load e = e :=
  argChecked_other (plainExpr_noDrops h)

mutual
/-- A plain place is located by no call that returns a reference. -/
theorem plainPlace_refs : (p : Place) → plainPlace p = true → ∀ tail, p.refCalls tail = tail
  | .var _, _, _ => rfl
  | .field p _, h, tail => by
    simp only [plainPlace] at h
    simp only [Place.refCalls, plainPlace_refs p h]
  | .index p i, h, tail => by
    simp only [plainPlace, Bool.and_eq_true] at h
    simp only [Place.refCalls, plainPlace_refs p h.1, plainExpr_refs i h.2]
  | .deref .., h, _ | .transferred _, h, _ => by simp [plainPlace] at h

/-- No place of a plain expression is located by a call that returns a
reference. -/
theorem plainExpr_refs : (e : Expr) → plainExpr e = true → ∀ tail, e.refCalls tail = tail
  | .int _, _, _ | .bool _, _, _ => by simp [Expr.refCalls]
  | .place p, h, tail => by simp only [plainExpr] at h; simp only [Expr.refCalls, plainPlace_refs p h]
  | .call _ args, h, tail => by simp only [plainExpr] at h; simp only [Expr.refCalls, plainArgs_refs args h]
  | .unary _ a, h, tail => by simp only [plainExpr] at h; simp only [Expr.refCalls, plainExpr_refs a h]
  | .binary _ a b, h, tail => by
    simp only [plainExpr, Bool.and_eq_true] at h
    simp only [Expr.refCalls, plainExpr_refs a h.1, plainExpr_refs b h.2]
  | .str _, h, _ | .transfer _, h, _ | .copy _, h, _ | .method .., h, _ | .list .., h, _ | .listInit .., h, _
  | .withDrops .., h, _ | .temp .., h, _ | .num _, h, _ | .funRef _, h, _ | .callValue .., h, _ => by
    simp [plainExpr] at h

theorem plainArgs_refs : (es : List Expr) → plainArgs es = true → ∀ tail, refCallsIn es tail = tail
  | [], _, _ => by simp [refCallsIn]
  | e :: es, h, tail => by
    simp only [plainArgs, Bool.and_eq_true] at h
    simp only [refCallsIn, plainExpr_refs e h.1, plainArgs_refs es h.2]
end

end MojoGrimoire.Check.Untouched
