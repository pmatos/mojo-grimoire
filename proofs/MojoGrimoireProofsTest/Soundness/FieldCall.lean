import MojoGrimoireProofs.Soundness.FieldReturn
import MojoGrimoireProofs.Soundness.ScopedBody
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.StructEffect

/-! Returning from a checked call after writing through nested borrows. -/
namespace MojoGrimoireTest.Soundness.FieldCall

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def borrowed : Env := [("q", ⟨⟨0, [.field "left"]⟩, false, .struct "Pair", false⟩)]
private def field (x : Name) : Expr := .place (.field (.var "q") x)
private def params : List Param := [⟨.mutable, "a", .int⟩, ⟨.read, "copy", .int⟩, ⟨.mutable, "b", .int⟩]
private def args := [field "a", field "a", field "b"]

example : fieldWrites borrowed args params =
    [⟨0, [.field "left", .field "a"]⟩, ⟨0, [.field "left", .field "b"]⟩] := by rfl

private def offset : FunDecl :=
  {name := "offset", params := params, result := .int, body :=
    [.assign (.var "a") (.int 7), .assign (.var "b") (.place (.var "copy")), .ret (some (.place (.var "a")))]}

private def pairParams : List Param := [⟨.mutable, "q", .struct "Pair"⟩, ⟨.read, "r", .struct "Pair"⟩]
private def relay : FunDecl :=
  {name := "relay", params := pairParams, result := .int, body :=
    [.assign (.field (.var "q") "a") (.place (.field (.var "r") "b")), .ret (some (.call "offset" args))]}
private def stamp : FunDecl :=
  {name := "stamp", params := pairParams, result := .noneType, body :=
    [.assign (.field (.var "q") "a") (.int 7)]}

private def caller : FunDecl :=
  {name := "f", params := [⟨.mutable, "p", .struct "Outer"⟩], result := .noneType, body := []}
private def outer : Env := [("p", ⟨⟨0, []⟩, false, .struct "Outer", false⟩)]
private def pairArgs : List Expr := [.place (.field (.var "p") "left"), .place (.field (.var "p") "right")]
private def left : Ref := ⟨0, [.field "left"]⟩
private def first : Ref := ⟨0, [.field "left", .field "a"]⟩
private def right : Ref := ⟨0, [.field "right"]⟩
example : fieldWrites outer pairArgs pairParams = [left] := by rfl

private def pair (a b : Int) : Value := .struct "Pair" [("a", .int a), ("b", .int b)]

end MojoGrimoireTest.Soundness.FieldCall
