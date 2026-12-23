import MojoGrimoireProofs.Soundness.FieldArguments
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs

/-! Passing a pair's fields through a mutable parameter. -/
namespace MojoGrimoireTest.Soundness.FieldArguments
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def params : List Param := [⟨.mutable, "a", .int⟩, ⟨.read, "copy", .int⟩, ⟨.mutable, "b", .int⟩]

private def caller : FunDecl :=
  {name := "relay", params := [⟨.mutable, "p", .struct "Pair"⟩], result := .noneType, body := []}
private def field (f : Name) : Expr := .place (.field (.var "p") f)
private def args := [field "a", field "a", field "b"]

private def pairTy := Ty.struct "Pair"
private def readPair (x : Name) : Param := ⟨.read, x, pairTy⟩
private def mutPair : Param := ⟨.mutable, "w", pairTy⟩
private def mutInt : Param := ⟨.mutable, "i", .int⟩
private def nested (part : Name) : Expr := .place (.field (.field (.var "p") part) "a")

private def borrowed : Env := [("p", ⟨⟨0, [.field "left"]⟩, false, pairTy, false⟩)]
private def pairValue : Value := .struct "Pair" [("a", .int 1), ("b", .int 2)]

end MojoGrimoireTest.Soundness.FieldArguments
