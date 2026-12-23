import MojoGrimoireTest.Soundness.ListCallOutcome
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.ListChecked
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCleanup

/-! Binding the same list twice, including an empty list. -/

namespace MojoGrimoireTest.Soundness.ListBinding
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

-- The pinned compiler gives the same output for both calls.
private def sample : String :=
  "def pair(a: List[Int], b: List[Int]):\n    print(a[0], b[1])\n\n" ++
  "def empty(a: List[Bool], b: List[Bool]):\n    print(len(a), len(b))\n\n" ++
  "def main():\n    var xs: List[Int] = [10, 20]\n    var ys = List[Bool]()\n" ++
  "    pair(xs, xs)\n    empty(ys, ys)\n    xs.append(30)\n    print(xs[2])\n"

#guard listCallOutcome 10000 sample == some (.finished ["10 20", "0 0", "30"])

private def rejection (body caller : String) : Option CheckError := do
  let text := "def f(xs: List[Int]):\n    " ++ body ++ "\n\ndef main():\n    " ++ caller ++ "\n    f(ys)\n"
  let .rejected r ← listCallOutcome 10000 text | none
  return r.error

#guard rejection "print(len(xs))" "var ys = List[Bool]()" matches some (.typeMismatch ..)
#guard rejection "xs[0] = 2" "var ys: List[Int] = [1]" matches some (.immutablePlace ..)
#guard rejection "xs.append(2)" "var ys: List[Int] = [1]" matches some (.immutablePlace ..)
#guard rejection "print(len(xs))" "var ys: List[Int]" == some (.uninitializedUse (.var "ys"))

private def reads : List Expr := [.place (.var "xs"), .place (.var "xs")]

private def mixed : List Param := [⟨.mutable, "a", .list .int⟩, ⟨.read, "b", .list .int⟩]

private def source : String :=
  "def len(a: List[Int], b: List[Int]) -> Int:\n    return a[0] + b[1]\n\n" ++
  "def forward(xs: List[Int]) -> Int:\n    return len(xs, xs)\n\n" ++
  "def main():\n    var xs: List[Int] = [10, 20]\n    print(forward(xs))\n"

#guard listCallOutcome 10000 source == some (.finished ["30"])

private def distinct : List Expr := [.place (.var "dst"), .place (.var "src")]

-- x and y have different names but share a cell in the nested call.
private def relay (decl : String) (dst : String := "ys") : Option Outcome :=
  listCallOutcome 10000 <| "def combine(a: List[Int], mut dst: List[Int], b: List[Int]):\n    dst.append(a[0] + b[0])\n\n" ++
    "def forward(x: List[Int], y: List[Int], mut z: List[Int]):\n    combine(x, z, y)\n\n" ++
    "def main():\n    var xs: List[Int] = [10]\n    " ++ decl ++ "\n    forward(xs, xs, " ++ dst ++
    ")\n    print(xs[0], ys[0])\n"

#guard relay "var ys = List[Int]()" == some (.finished ["10 20"])

#guard relay "var ys = List[Int]()" "xs" == some (.rejected ⟨"main", .argumentExclusivity (.var "xs")⟩)
#guard relay "ref ys = xs" == some (.rejected ⟨"main", .argumentExclusivity (.var "ys")⟩)
#guard relay "var ys = List[Bool]()" == some (.rejected ⟨"main", .typeMismatch (.list .int) (.list .bool)⟩)
#guard relay "var ys: List[Int]" == some (.rejected ⟨"main", .uninitializedUse (.var "ys")⟩)

end MojoGrimoireTest.Soundness.ListBinding
