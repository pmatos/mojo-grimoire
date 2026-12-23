import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.StructEffect
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
Two writes through a borrow of a nested pair, and source examples of
sibling arguments, a repeated argument and a temporary passed mutably.
-/

namespace MojoGrimoireTest.Soundness.StructWrite

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

private def original : Value :=
  .struct "Pair" [("a", .int 4), ("b", .int 2)]

private def container : Value :=
  .struct "Outer" [("left", original), ("right", .uninit)]

private def left : Ref := ⟨0, [.field "left"]⟩
private def first : Ref := ⟨0, [.field "left", .field "a"]⟩
private def second : Ref := ⟨0, [.field "left", .field "b"]⟩
private def right : Ref := ⟨0, [.field "right"]⟩

private def borrowed : Env := [("p", ⟨left, false, .struct "Pair", false⟩)]

private def siblingArgs : List Arg := [.place first, .place second]

private def outer : Env := [("o", ⟨⟨0, []⟩, false, .struct "Outer", false⟩)]

example : ¬ PlacesApart [⟨.read, "p", .struct "Pair"⟩, ⟨.mutable, "q", .struct "Pair"⟩]
    [.place left, .place left] := by
  simp [PlacesApart, Overlaps]

private def siblings : String :=
  "@fieldwise_init\nstruct Pair(Movable):\n    var a: Int\n    var b: Int\n\n" ++
  "@fieldwise_init\nstruct Outer(Movable):\n    var left: Pair\n    var right: Pair\n\n" ++
  "def bump(mut a: Int, mut b: Int):\n    a += 1\n    b += 10\n\n" ++
  "def change(mut p: Outer):\n" ++
  "    p.left.a = p.right.b\n" ++
  "    bump(p.left.a, p.left.b)\n" ++
  "    bump(p.left.a, p.right.a)\n\n" ++
  "def main():\n" ++
  "    var p = Outer(Pair(1, 2), Pair(3, 4))\n" ++
  "    change(p)\n" ++
  "    print(p.left.a, p.left.b, p.right.a, p.right.b)\n"

private def outcome (text : String) : Option Outcome := do
  let source ← (parse text).toOption.bind SourceProgram.ofCore?
  match checkSource source with
  | .error r => return .rejected r
  | .ok ir => return runMain ir.core 1000

private def forwarded : String :=
  (siblings.replace "def change" "def assign(mut q: Pair):\n    q.a = q.b\n    q.b = 10\n\ndef change").replace
    "p.left.a = p.right.b" "assign(p.left)"

#guard outcome siblings == some (.finished ["6 12 13 4"])
#guard outcome forwarded == some (.finished ["4 20 13 4"])

private def rejection (text : String) : Option CheckError := do
  let .rejected r ← outcome text | none
  return r.error

#guard rejection (siblings.replace "p.left.b)" "p.left.a)") ==
  some (.argumentExclusivity (.field (.field (.var "p") "left") "a"))
#guard rejection (siblings.replace "change(p)" "change(Outer(Pair(1, 2), Pair(3, 4)))") ==
  some (.immutablePlace (.var "change"))

end MojoGrimoireTest.Soundness.StructWrite
