import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run

/-!
Tests of which operands are constants, by the transfer of each (#1600). Each expected
outcome is the compiler's (the pinned nightly), recorded for the same expressions in
`tests/sweep/syntax/constants_*.cases.json`.
-/

namespace MojoGrimoireTest.Check.ConstantOperand

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- The program that prints the value transferred out of `e`. -/
private def transferOf (e : String) : Option Program :=
  (parseSubset s!"def main():\n    var x = 3\n    print(({e})^, x)\n").toOption

/-- Whether transferring `e` is an error, since it is a constant. -/
private def constant (e : String) : Bool :=
  match checkProgram <$> transferOf e with
  | some (.error e) => MojoGrimoire.Driver.CheckError.className e.error == "transferFromConstant"
  | _ => false

/-- What the transfer of `e` prints, when `e` is a value of its own. -/
private def value (e : String) : Option Outcome := do
  let prog ← transferOf e
  guard (checkProgram prog).isOk
  pure (run prog 100000)

-- Literals and the operators on them.
#guard ["1", "1.5", "True", "None", "\"a\"", "1 + 2", "7 // 2", "2 ** 3", "7 / 2", "1.5 * 2",
  "1.5 // 1", "1 < 2", "-3", "~7", "not True", "not 3", "1 << 3", "True == False"].all constant
#guard value "1.5 ** 2" == some (.finished ["2.25 3"])
#guard value "1 and 2" == some (.finished ["2 3"])
#guard value "1 + x" == some (.finished ["4 3"])

-- `+` joins two texts, and the other operators on them are calls.
#guard ["\"a\" + \"b\"", "\"a\" + \"b\" + \"c\""].all constant
#guard value "\"a\" * 3" == some (.finished ["aaa 3"])
#guard value "\"a\" < \"b\"" == some (.finished ["True 3"])
#guard value "not \"a\"" == some (.finished ["False 3"])
#guard value "\"a\" + String(\"b\")" == some (.finished ["ab 3"])

-- A number type converts an integer constant, and `Int` a converted number.
#guard ["Int(3)", "UInt8(300)", "Float64(1)", "Int(Int(3))"].all constant
#guard value "Float64(1.5)" == some (.finished ["1.5 3"])
#guard value "Float64(Int(2))" == some (.finished ["2.0 3"])
#guard value "Int(True)" == some (.finished ["1 3"])

-- Of the operators on a converted number, `//`, `%` and `**` are calls.
#guard ["1 + Int(2)", "Int(7) / 2", "Int8(7) << 1", "-Int(1)", "Int(1) < 2", "7 - Int(2)"].all constant
#guard value "Int(7) // 2" == some (.finished ["3 3"])
#guard value "7 % Int(2)" == some (.finished ["1 3"])
#guard value "Int8(7) ** 2" == some (.finished ["49 3"])

end MojoGrimoireTest.Check.ConstantOperand
