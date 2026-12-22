import MojoGrimoire.Parse.InferExpr

/-!
Literal formation shared by fresh inference and comparison retyping.
These tests pin the existing forms and inferred types before the policy
moves: the literal's annotation and its result type are intentionally
different when no type is expected.
-/

namespace MojoGrimoireTest.Parse.LiteralFormation

open MojoGrimoire.Core MojoGrimoire.Parse

private def env : TyEnv := { vars := [("x", .int)], resolved := [] }

private def prog : Program := { structs := [], funs := [] }

/-- Open literals and the form and type each expectation gives them. -/
private def cases : List (Ty × List Expr × (Expr × Option Ty)) := [
  (.int, [.place (.var "x")], (.place (.var "x"), some .int)),
  (.int, [.int 3], (.list .int [.int 3], some .int)),
  (.int, [.bool true], (.list .unknown [.bool true], some (.array .bool 1))),
  (.int, [.place (.var "missing")], (.list .unknown [.place (.var "missing")], none)),
  (.int, [], (.list .int [], some .int)),
  (.int, [.int 1, .int 2], (.list .int [.int 1, .int 2], some .int)),
  (.unknown, [], (.list .unknown [], none)),
  (.unknown, [.int 1, .bool true],
    (.list .unknown [.int 1, .bool true], some (.array .int 2))),
  (.bool, [.int 1], (.list .unknown [.int 1], some (.array .int 1))),
  (.list .int, [.list .unknown [.place (.var "x")]],
    (.list (.list .int) [.place (.var "x")], some (.list .int))),
  (.array (.array .int 1) 2, [.list .unknown [.int 1]],
    (.list (.array (.array .int 1) 2) [.list (.array .int 1) [.int 1]],
      some (.array (.array .int 1) 2))),
  (.unknown, [.list .unknown []], (.list .unknown [.list .unknown []], none))]

-- Both adapters preserve the policy, including ill-typed literals whose
-- rejection belongs to validation rather than inference.
#guard cases.all fun (expected, elements, result) =>
  inferExpr prog env expected (.list .unknown elements) == result

#guard cases.all fun (expected, elements, result) =>
  env.retype prog expected (.list .unknown elements) == result

-- An operation on literals is a literal, folded as it is read (#1331).
#guard inferExpr prog env .int (.list .unknown [.binary .add (.int 1) (.int 2)]) ==
  (.list .int [.int 3], some .int)

-- An explicit annotation wins over an outer expectation. In particular,
-- a literal already annotated Int does not collapse its sole element.
#guard inferExpr prog env .int (.list (.list .bool) [.bool true]) ==
  (.list (.list .bool) [.bool true], some (.list .bool))

#guard inferExpr prog env .int (.list .int [.place (.var "x")]) ==
  (.list .int [.place (.var "x")], some .int)

#guard inferExpr prog env .int (.list .int [.list .unknown [.place (.var "x")]]) ==
  (.list .int [.list .unknown [.place (.var "x")]], some .int)

-- Retyping changes only open literals, and leaves other expressions alone.
#guard env.retype prog .int (.list (.list .bool) [.bool true]) ==
  (.list (.list .bool) [.bool true], none)

-- The shared interface owns both element expectations and result formation.
#guard cases.all fun (expected, elements, result) =>
  literalResult .unknown expected (fun u => env.retypeList prog u elements) == result

-- An explicit Int annotation expects no type of its elements. An open
-- nested singleton must therefore stay open rather than becoming x.
#guard literalResult .int .int (fun u =>
    inferList prog env [u] [.list .unknown [.place (.var "x")]]) ==
  (.list .int [.list .unknown [.place (.var "x")]], some .int)

end MojoGrimoireTest.Parse.LiteralFormation
