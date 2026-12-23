import MojoGrimoireTest.Soundness.ListCallOutcome
import MojoGrimoireProofs.Soundness.ListElementBorrow

/-! A mutable list element is passed in place, even for an integer. -/

namespace MojoGrimoireTest.Soundness.ListElementBorrow
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def first : Expr := .place (.index (.var "xs") (.int 0))
private def param : Param := ⟨.mutable, "a", .int⟩

private def sample (xs : String) : String :=
  "def next(mut i: Int) -> Int:\n    i += 1\n    print(i)\n    return i\n\n" ++
  "def bump(mut a: Int, b: Int):\n    a += b\n\n" ++
  "def flip(mut b: Bool):\n    b = not b\n\n" ++
  "def main():\n    var xs: List[Int] = " ++ xs ++ "\n    var i = 0\n" ++
  "    bump(xs[next(i)], next(i))\n    var ys: List[Bool] = [True]\n    flip(ys[0])\n" ++
  "    print(i, xs[0], xs[1], xs[2], ys[0])\n"

-- The second argument changes i again, after the element was chosen.
#guard listCallOutcome 1000 (sample "[10, 20, 30]") == some (.finished ["1", "2", "2 10 22 30 False"])
#guard listCallOutcome 1000 (sample "[10]") == some (.failed .indexOutOfBounds ["1"])

private def reject (body : String) : Option CheckError := do
  let .rejected r ← listCallOutcome 1000 ("def bump(mut a: Int):\n    a += 1\n\n" ++ body) | none
  return r.error

#guard reject "def main():\n    var xs: List[Int]\n    bump(xs[0])\n" matches some (.uninitializedUse ..)
#guard reject "def main():\n    var xs: List[Bool] = [False]\n    bump(xs[0])\n" matches some (.typeMismatch ..)
#guard reject ("def forward(xs: List[Int]):\n    bump(xs[0])\n\n" ++
  "def main():\n    var xs: List[Int] = [1]\n    forward(xs)\n") matches some (.immutablePlace ..)

end MojoGrimoireTest.Soundness.ListElementBorrow
