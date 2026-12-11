import MojoGrimoire.Check.Ownership

/-!
Equations for the destructions an expression holds and for the cleanup
owed while a getter is deferred. Validation proofs use these equations
when reading a place or an argument.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem placeDrops_var (x : Name) : placeDrops (.var x) = [] := by first | (rw [placeDrops]; done) | (rw [placeDrops]; rfl) | (unfold placeDrops; rfl) | (rw [placeDrops] <;> (intros; contradiction))
theorem placeDrops_field (q : Place) (f : Name) : placeDrops (.field q f) = placeDrops q := by first | (rw [placeDrops]; done) | (rw [placeDrops]; rfl) | (unfold placeDrops; rfl) | (rw [placeDrops] <;> (intros; contradiction))

theorem placeDrops_index (q : Place) (i : Expr) : placeDrops (.index q i) = placeDrops q ++ exprDrops i := by
  rw [placeDrops]

theorem exprDrops_int (n : Int) : exprDrops (.int n) = [] := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_bool (b : Bool) : exprDrops (.bool b) = [] := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_place (p : Place) : exprDrops (.place p) = placeDrops p := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_call (f : Name) (args : List Expr) : exprDrops (.call f args) = exprsDrops args := by
  first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_unary (op : UnOp) (a : Expr) : exprDrops (.unary op a) = exprDrops a := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_binary (op : BinOp) (a b : Expr) : exprDrops (.binary op a b) = exprDrops a ++ exprDrops b := by
  first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprsDrops_nil : exprsDrops [] = [] := by first | (rw [exprsDrops]; done) | (rw [exprsDrops]; rfl) | (unfold exprsDrops; rfl) | (rw [exprsDrops] <;> (intros; contradiction))
theorem exprsDrops_cons (e : Expr) (es : List Expr) : exprsDrops (e :: es) = exprDrops e ++ exprsDrops es := by
  first | (rw [exprsDrops]; done) | (rw [exprsDrops]; rfl) | (unfold exprsDrops; rfl) | (rw [exprsDrops] <;> (intros; contradiction))

/-- A call has cleanup until its getter is called only when it reads a
getter late; a literal, a place and an operator have none. -/
theorem getterHasCleanup_call (prog : Program) (f : Name) (args : List Expr) :
    getterHasCleanup prog (.call f args) = (lateGetter prog f && gettersHaveCleanup prog args) := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_int (prog : Program) (n : Int) : getterHasCleanup prog (.int n) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_bool (prog : Program) (b : Bool) : getterHasCleanup prog (.bool b) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_place (prog : Program) (p : Place) : getterHasCleanup prog (.place p) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_unary (prog : Program) (op : UnOp) (a : Expr) :
    getterHasCleanup prog (.unary op a) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_binary (prog : Program) (op : BinOp) (a b : Expr) :
    getterHasCleanup prog (.binary op a b) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem gettersHaveCleanup_nil (prog : Program) : gettersHaveCleanup prog [] = false := by
  first | (rw [gettersHaveCleanup]; done) | (rw [gettersHaveCleanup]; rfl) | (unfold gettersHaveCleanup; rfl) | (rw [gettersHaveCleanup] <;> (intros; contradiction))
theorem gettersHaveCleanup_cons (prog : Program) (e : Expr) (es : List Expr) :
    gettersHaveCleanup prog (e :: es) = (getterHasCleanup prog e || gettersHaveCleanup prog es) := by
  first | (rw [gettersHaveCleanup]; done) | (rw [gettersHaveCleanup]; rfl) | (unfold gettersHaveCleanup; rfl) | (rw [gettersHaveCleanup] <;> (intros; contradiction))

end MojoGrimoire.Check
