import MojoGrimoire.Check.FnTypes

/-!
Tests of how a function value converts (`fnConverts`) and how a place of
function type is bound (`sameShape`), as the 1.4 nightly does (#1398).
-/

namespace MojoGrimoireTest.Check.FnConverts

open MojoGrimoire.Core MojoGrimoire.Check

/-- `def(x: Int) thin -> Int`, its parameter named `x` or unnamed. -/
private def inner (x : Option Name) : Ty := .fn (.cons x .read .int .nil) .int false

/-- `def(f: t) thin -> Int`, its parameter named `f` or unnamed. -/
private def outer (f : Option Name) (t : Ty) : Ty := .fn (.cons f .read t .nil) .int false

-- A value converts by the names of its own parameters.
#guard fnConverts (inner (some "x")) (inner none)
#guard fnConverts (inner none) (inner (some "y"))
#guard fnConverts (outer (some "f") (inner (some "x"))) (outer none (inner (some "x")))
-- The function types inside it keep their names.
#guard !fnConverts (outer (some "f") (inner (some "x"))) (outer (some "f") (inner none))
#guard !fnConverts (outer none (inner none)) (outer none (inner (some "x")))
-- A place bound `mut` or `ref` may differ in names at any depth.
#guard sameShape (outer (some "f") (inner (some "x"))) (outer none (inner none))
-- Inside a list, names must match, even for a bound place.
#guard !sameShape (.list (inner (some "x"))) (.list (inner none))

end MojoGrimoireTest.Check.FnConverts
