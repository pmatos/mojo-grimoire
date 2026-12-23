import MojoGrimoireProofs.Soundness.ListFragmentV2
import MojoGrimoireProofs.Soundness.StructFunctionsV1
import MojoGrimoire.Parse.Infer

/-!
The soundness fragments as decision procedures, for
`scripts/fragment_counts.lean`, which counts the conformance programs that
each covers, and for the tests that a program is in a fragment or not
(`docs/decisions/lean-model-trust.md#widening-a-fragment`). Each entry of
`registry` decides its fragment through a `Decidable` instance, so what it
reports is what the fragment says. A new fragment, and each version
`F.vN` of a widening, joins `registry` in the PR that defines it.

The syntax trees compare by `Place.beq`, `Expr.beq` and `Stmt.beq`, which
`Place.beq_iff`, `Expr.beq_iff` and `stmtBeq_iff` show to be equality;
the declarations of a program derive their equality from those.
-/

namespace MojoGrimoireTest.Soundness.Fragments

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse
open MojoGrimoire.Soundness

theorem exprBeqOption_iff (a b : Option Expr) : Expr.beqOption a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Expr.beqOption, Expr.beq_iff]

private theorem placeBeq_eq (p q : Place) : (p == q) = Place.beq p q := rfl

mutual
/-- The executable comparison of statements is tree equality. -/
theorem stmtBeq_iff (s t : Stmt) : s.beq t = true ↔ s = t := by
  match s with
  | .pass | .decl .. | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _ | .ifElse .. |
    .whileLoop .. | .ret _ | .drop _ | .dropIfPresent _ | .loopExit _ =>
    cases t <;> simp [Stmt.beq, placeBeq_eq, Place.beq_iff, Expr.beq_iff, Expr.beqList_iff,
      exprBeqOption_iff, stmtBeqList_iff, and_assoc]
termination_by structural s

/-- The executable comparison of blocks is equality. -/
theorem stmtBeqList_iff (ss ts : List Stmt) : Stmt.beqList ss ts = true ↔ ss = ts := by
  match ss with
  | [] | _ :: _ => cases ts <;> simp [Stmt.beqList, stmtBeq_iff, stmtBeqList_iff]
termination_by structural ss
end

instance : DecidableEq Place := fun a b => decidable_of_iff _ (Place.beq_iff a b)
instance : DecidableEq Expr := fun a b => decidable_of_iff _ (Expr.beq_iff a b)
instance : DecidableEq Stmt := fun a b => decidable_of_iff _ (stmtBeq_iff a b)

deriving instance DecidableEq for Param
deriving instance DecidableEq for FunDecl
deriving instance DecidableEq for StructDecl
deriving instance DecidableEq for Member
deriving instance DecidableEq for Decl

instance : DecidablePred ScalarFunctions := fun prog => by
  unfold ScalarFunctions; infer_instance

instance : DecidablePred ListFunctions.v2 := fun prog => by
  unfold ListFunctions.v2; infer_instance

instance : DecidablePred ListFunctions := inferInstanceAs (DecidablePred ListFunctions.v2)

instance : DecidablePred ListFunctions.v1 := fun prog => by
  unfold ListFunctions.v1; infer_instance

instance : DecidablePred StructFunctions.v1 := fun prog => by
  unfold StructFunctions.v1; infer_instance

instance : DecidablePred StructFunctions := inferInstanceAs (DecidablePred StructFunctions.v1)

instance : DecidablePred StructFunctions.fieldwise := fun prog => by
  unfold StructFunctions.fieldwise; infer_instance

/-- The internal fragment of the shared proofs is no entry of `registry`,
since no pinned theorem is about it. -/
instance : DecidablePred OpFunctions := fun prog => by
  unfold OpFunctions; infer_instance

/-- A new struct example must distinguish the public fragment from its
fieldwise predecessor and also belong to the shared proof grammar. -/
def addedByStructV1 (prog : Program) : Bool :=
  decide (StructFunctions prog) && !decide (StructFunctions.fieldwise prog) && decide (OpFunctions prog)

example : StructFunctions = StructFunctions.v1 := rfl

private def readField : String :=
  "@fieldwise_init\nstruct Box(Movable):\n    var n: Int\n\n" ++
  "def get(box: Box) -> Int:\n    return box.n\n\n" ++
  "def main():\n    print(get(Box(1)))\n"

end MojoGrimoireTest.Soundness.Fragments
