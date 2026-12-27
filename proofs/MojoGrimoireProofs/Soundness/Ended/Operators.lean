import MojoGrimoireProofs.Soundness.Ended.Elements

/-!
The operators on values that take no function of the program (`Flat`) change nothing of the machine, and give
such a value or get stuck.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {v : Value}

theorem still_asTruth (v : Value) : Still (asTruth v) fun b => truthOf v = some b := by
  unfold asTruth; split
  · exact .pure (by assumption)
  · exact .stuck _

theorem still_asBool (v : Value) : Still (asBool v) fun b => v = .bool b := by
  unfold asBool; split
  · exact .pure rfl
  · exact .stuck _

theorem flat_int {n : Int} : Flat (.int n) := by simp [Flat]
theorem flat_intLit {n : Int} : Flat (.intLit n) := by simp [Flat]
theorem flat_bool {b : Bool} : Flat (.bool b) := by simp [Flat]
theorem flat_none : Flat .none := by simp [Flat]

theorem still_unary {op : UnOp} (hop : ∀ t, op ≠ .cast t) (h : Flat v) : Still (unary op v) Flat := by
  unfold unary
  split <;> first
    | exact .pure flat_int
    | exact .pure flat_intLit
    | exact .pure flat_bool
    | exact .pure h
    | exact .stuck _
    | exact (still_asTruth _).bind fun _ _ => .pure flat_bool
    | exact (hop _ rfl).elim
    | (simp [Flat] at h; done)

theorem still_scalarBinary (op : BinOp) (x y : ScalarInt) (c : Unit → Bool) :
    Still (scalarBinary op x y c) fun _ => True := by
  have rest : Still (do
      let some o := op.intOp? |
        if op == .div then return .ofInt x.kind (x.toInt.tdiv y.toInt)
        stuck "an operator that numbers lack"
      match o.eval x y with
      | .ok r => pure r
      | .error .negativeExponent => fail .negativePower
      | .error .shiftOutsideWidth => throw (.outside "a shift by a count outside the width of its type")
      | .error .mixedKinds => stuck "operands of two number types" : EvalM ScalarInt) fun _ => True := by
    split
    · split <;> first | exact .pure trivial | exact .fail _ | exact .stuck _ | exact .throw (e := .outside _) trivial
    · split
      · exact .pure trivial
      · exact .stuck _
  unfold scalarBinary
  simp only [] at rest ⊢
  split
  · split
    · exact rest
    · exact (Still.throw (e := .outside _) (P := fun _ => True) trivial).bind fun _ _ => rest
  · exact rest

theorem still_binary (op : BinOp) {a b : Value} (ha : Flat a) (hb : Flat b) (c : Unit → Bool) :
    Still (binary op a b c) Flat := by
  have ints (x y : Int) : Still (intBinary op x y c) Flat := by
    unfold intBinary
    split <;> first
      | exact .pure flat_int | exact .pure flat_intLit | exact .pure flat_bool
      | exact (still_scalarBinary ..).bind fun _ _ => .pure flat_int
  have literals (x y : Int) : Still (literalBinary op x y) Flat := by
    unfold literalBinary
    split <;> first | exact .pure flat_int | exact .pure flat_intLit | exact .pure flat_bool | exact .fail _ | exact .throw (e := .outside _) trivial
  have bits (x y : Bool) : Still (computed op (.bool x) (.bool y) c) Flat := by
    unfold computed
    refine Still.bind (P := fun _ => True) ?_ fun _ _ => .pure flat_bool
    split <;> first | exact .pure trivial | exact .stuck _
  unfold binary
  split
  · cases a <;> cases b <;> first
      | (simp [Flat] at ha; done)
      | (simp [Flat] at hb; done)
      | exact ints ..
      | exact literals ..
      | exact bits ..
      | exact .stuck _
  · cases a <;> cases b <;> first
      | (simp [Flat] at ha; done)
      | (simp [Flat] at hb; done)
      | (simp only []; split <;> first | exact .pure flat_int | exact .pure flat_intLit | exact .pure flat_bool | exact .stuck _)

end MojoGrimoire.Soundness.Ended
