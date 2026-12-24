import MojoGrimoireTest.Soundness.ListCallOutcome
import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ListLiteral
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead

/-! A borrowed literal is built from its operands when the arguments are read. -/

namespace MojoGrimoireTest.Soundness.ListTemporary
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def params : List Param := [⟨.read, "a", .list .int⟩, ⟨.read, "b", .list .bool⟩]
private def args : List Expr := [.list (.list .int) [.place (.var "x"), .int 3], .list (.list .bool) []]
private def locals : Env := [("x", ⟨⟨0, []⟩, true, .int, false, none⟩)]

private def decls (mode : String) : String :=
  "def show(" ++ mode ++ "xs: List[Int]):\n    print(len(xs))\n\n" ++
  "def flags(xs: List[Bool]):\n    print(len(xs))\n\ndef main():\n    "

private def forms : String := decls "" ++ "show([1, 2])\n    show(List[Int]())\n    show([])\n" ++
  "    flags([True, False])\n    flags(List[Bool]())\n    flags([])\n"

private def body : Option (List Stmt) := do
  let p ← (MojoGrimoire.Parse.parse forms).toOption
  return (← findFun p "main").body

#guard body matches some [
  .expr (.call "show" [.list (.list .int) [.int 1, .int 2]]),
  .expr (.call "show" [.list (.list .int) []]),
  .expr (.call "show" [.list (.list .int) []]),
  .expr (.call "flags" [.list (.list .bool) [.bool true, .bool false]]),
  .expr (.call "flags" [.list (.list .bool) []]),
  .expr (.call "flags" [.list (.list .bool) []])]

#guard listCallOutcome 1000 forms == some (.finished ["2", "0", "0", "2", "0", "0"])

private def late : String :=
  "def bump(mut x: Int) -> Int:\n    x += 1\n    print(x)\n    return x\n\n" ++
  "def inspect(xs: List[Int], y: Int, zs: List[Int]):\n" ++
  "    print(xs[0], xs[1], y, zs[0], zs[1])\n\ndef main():\n    var x = 1\n" ++
  "    inspect([x, bump(x)], bump(x), [x, bump(x)])\n    print(x)\n"

#guard listCallOutcome 1000 late == some (.finished ["2", "3", "4", "4 2 3 4 4", "4"])

private def reject (text : String) : Option CheckError := do
  let .rejected r ← listCallOutcome 1000 text | none
  return r.error

#guard reject (decls "" ++ "show([True])\n") matches some (.typeMismatch ..)
#guard reject (decls "" ++ "show(List[Bool]())\n") matches some (.typeMismatch ..)
#guard reject (decls "mut " ++ "show([1, 2])\n") matches some (.immutablePlace ..)

end MojoGrimoireTest.Soundness.ListTemporary
