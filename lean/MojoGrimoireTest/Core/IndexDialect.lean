import MojoGrimoire.Core.FoldedIndices

/-!
Tests of the operations on indices of inline MLIR (#2505). Each expected value is the compiler's (the
pinned nightly), as `tests/sweep/inline-mlir/` and `tests/sweep/mlir-edges/` record it.
-/

namespace MojoGrimoireTest.Core.IndexDialect

open MojoGrimoire.Core

private def least : Int := -2 ^ 63

private def running (op : Name) (a b : Int) : Option Int := (indexResult .running op a b).map wrap

-- Sums and products wrap.
#guard [running "add" (2 ^ 63 - 1) 1, running "sub" least 1, running "mul" (2 ^ 62) 4] == [some least, some (2 ^ 63 - 1), some 0]
-- The three ways to round, and the sign of the remainder.
#guard ["divs", "floordivs", "ceildivs", "rems"].map (running · (-7) 2) == [some (-3), some (-4), some (-3), some (-1)]
-- Without signs.
#guard ["divu", "remu", "ceildivu"].map (running · (-1) 10) == [some 1844674407370955161, some 5, some 1844674407370955162]
#guard ["maxs", "maxu", "mins", "minu"].map (running · (-1) 1) == [some 1, some (-1), some (-1), some 1]
#guard ["shl", "shrs", "shru"].map (running · (-8) 1) == [some (-16), some (-4), some (2 ^ 63 - 4)]
-- An operation that the processor cannot do has no result as the program runs.
#guard [running "divs" 1 0, running "divs" least (-1), running "shl" 1 64, running "shrs" 1 (-1)] == [none, none, none, none]
-- The last three have one while the program is built.
#guard ["divs", "rems"].map (indexResult .building · least (-1) |>.map wrap) == [some least, some 0]
#guard [indexResult .building "shl" 1 64, indexResult .building "shrs" (-1) 64] == [some 0, some (-1)]
-- The rounding up of the smallest index depends on when it is computed.
#guard [IndexPhase.running, .folded, .building].map (indexResult · "ceildivs" least 2) == [some (2 ^ 62), some (2 ^ 62), some (-2 ^ 62)]
-- A function that the compiler evaluates divides with signs.
#guard ["divu", "remu"].map (indexResult .inlined · (-7) 2) == [some (-3), some (-1)]

-- An operation is a constant when indices of 32 bits agree.
#guard ["divs", "divu", "maxs", "maxu"].map (foldedResult? · (3 * 2 ^ 30) 7) == [none, some 460175067, none, some (3 * 2 ^ 30)]
#guard ["divs", "divu", "maxs", "maxu"].map (foldedResult? · (-9) 7) == [some (-1), none, some 7, some (-9)]
#guard ["add", "mul", "and"].all fun op => (foldedResult? op (2 ^ 40 + 3) (3 * 2 ^ 30)).isSome
#guard [31, 32].map (foldedResult? "shl" 5) == [some (5 * 2 ^ 31), none]
#guard [foldedResult? "divs" least (-1), foldedResult? "divs" 1 0] == [some least, none]

/-- The numbers of the constants. -/
private def folded (e : Expr) : Option (Int × Bool) := foldedIndex? 10 e

private def add (a b : Expr) : Expr := .call (mlirCallee "index.add") [a, b]

private def three : Expr := indexConstant 3

private def x : Expr := .place (.var "x")

#guard folded (add three three) == some (6, true)
#guard folded (add three x) == none
-- A product with a zero on the right is a constant, though its left operand runs.
#guard folded (.call (mlirCallee "index.mul") [x, indexConstant 0]) == some (0, false)
#guard folded (.call (mlirCallee "index.mul") [indexConstant 0, x]) == none
-- Numbers that are written, and those that a call gives.
#guard writtenSum? (.binary .shiftLeft (.call "Int" [.int 3]) (.int 2)) == some 12
#guard writtenSum? (.binary .add (.call "UInt8" [.int 200]) (.int 100)) == some 44
#guard writtenSum? (.binary .mod (.call "Int" [.int 7]) (.int 4)) == none
#guard writtenSum? (.binary .mod (.int 7) (.int 4)) == some 3

end MojoGrimoireTest.Core.IndexDialect
