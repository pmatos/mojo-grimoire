import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.FieldBody

/-! A function may pass on the parts that its caller allowed it to write. -/
namespace MojoGrimoireTest.Soundness.FieldBody
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def a : Param := ⟨.mutable, "a", .int⟩
private def b : Param := ⟨.mutable, "b", .int⟩
private def p : Param := ⟨.mutable, "p", .struct "Outer"⟩
private def bump : FunDecl :=
  {name := "bump", params := [a, b], result := .noneType, body :=
    [.assign (.var "a") (.int 7), .assign (.var "b") (.place (.var "a"))]}

private def field (side name : Name) : Place := .field (.field (.var "p") side) name
private def leftA := field "left" "a"
private def leftB := field "left" "b"
private def rightB := field "right" "b"
private def args : List Expr := [.place leftA, .place leftB]
private def relay : FunDecl :=
  {name := "relay", params := [p], result := .noneType, body :=
    [.assign leftA (.place rightB), .expr (.call "bump" args)]}
private def readOnlyRelay := {relay with params := [{p with conv := .read}]}

private def pair (x y : Int) : Value := .struct "Pair" [("a", .int x), ("b", .int y)]
private def outer : Env := [("p", ⟨⟨0, []⟩, false, .struct "Outer", false, none⟩)]

private def negated : Expr := .unary .neg (.place rightB)
private def change : FunDecl := {relay with body := [.assign leftA negated]}

end MojoGrimoireTest.Soundness.FieldBody
