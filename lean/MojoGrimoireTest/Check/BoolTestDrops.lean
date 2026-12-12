import MojoGrimoire.Check.Binary

/-!
The inversion that inference makes for `not` on a struct's test, when
`__bool__` gives no `Bool` (`MojoGrimoire.Core.UnOp.invert`, #420). The
check takes the `__invert__` of what the test gives: an `Int` gives an
`Int`, a `Bool` a `Bool`, a struct its method's result, and a type
without `__invert__` is `missingMethod`. A `var`-free, release-wrapped
operand no longer changes how `not` is typed, as #38 required.
-/

namespace MojoGrimoireTest.Check.BoolTestDrops

open MojoGrimoire.Core MojoGrimoire.Check

private def plain : StructDecl :=
  { name := "S", fields := [], copying := .none, fieldwiseInit := false, init := .none,
    deinit := .none, methods := [] }

private def invert : StructDecl :=
  { name := "W", fields := [], copying := .none, fieldwiseInit := false, init := .none,
    deinit := .none,
    methods := [⟨"__invert__", [⟨.read, "self", .struct "W"⟩], .bool, [], none, false⟩] }

private def prog : Program := { structs := [plain, invert], funs := [] }

private def test : Expr := .call (methodCallee "S" "__bool__") [.place (.var "s")]

private def wrapped : Expr := .withDrops test [] [] [.var "s"]

private def inverts : Except CheckError Ty → Bool
  | .ok .int => true
  | _ => false

private def invertsToBool : Except CheckError Ty → Bool
  | .ok .bool => true
  | _ => false

private def missingInvert (t : Ty) : Except CheckError Ty → Bool
  | .error (.missingMethod u m) => u == t && m == "__invert__"
  | _ => false

private def noMisfit : Option CheckError → Bool
  | none => true
  | _ => false

#guard inverts (methodUnaryTy prog .invert test .int)
#guard inverts (methodUnaryTy prog .invert wrapped .int)
#guard invertsToBool (methodUnaryTy prog .invert wrapped .bool)
#guard invertsToBool (methodUnaryTy prog .invert wrapped (.struct "W"))
#guard missingInvert (.struct "S") (methodUnaryTy prog .invert wrapped (.struct "S"))
#guard missingInvert (.list .int) (methodUnaryTy prog .invert wrapped (.list .int))
#guard noMisfit (unaryOperandMisfit prog .invert wrapped (some .int))
#guard (unaryOperandMisfit prog .invert wrapped (some (.list .int))).isSome

end MojoGrimoireTest.Check.BoolTestDrops
