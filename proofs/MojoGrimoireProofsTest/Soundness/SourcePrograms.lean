import MojoGrimoireProofs.Soundness.SourcePrograms
import MojoGrimoire.Check.Program
import MojoGrimoire.Elab.Program

/-! The conditions of `SourceShape`. They hold of a program that source text
gives. A program with an internal name of the model, or with a conversion to a
named number type, does not meet them. An accepted program that meets them is
sound for any fuel and stack depth. -/

namespace MojoGrimoireTest.Soundness.SourcePrograms

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Soundness

/-- `def twice(x: Int) -> Int: return x + x` beside a `main` that prints `e`. -/
private def printing (e : Expr) : Program :=
  { structs := [], funs := [⟨"twice", [⟨.read, "x", .int⟩], .int,
      [.ret (some (.binary .add (.place (.var "x")) (.place (.var "x"))))], none, false⟩,
    ⟨"main", [], .noneType, [.print [e]], none, false⟩] }

private def program : Program := printing (.call "twice" [.int 21])

/-- Whether the calls in the functions of `p` name what a program can write. -/
private def plainCalls (p : Program) : Bool := p.funs.all fun fd => sourceBlock p fd.body

#guard (checkProgram program).isOk
#guard plainCalls program
#guard Ended.program (elabProgram program)
#guard runMain (elabProgram program) 100 == .finished ["42"]

-- A function that names the type of its errors, and one that raises Mojo's `Error`.
#guard !decide (PlainErrors { program with funs := program.funs.map ({ · with raises := .error .int }) })
#guard decide (PlainErrors { program with funs := program.funs.map ({ · with raises := .plain }) })
-- A parameter with an origin of its own, and the types that name one.
#guard decide (PlainOrigins program)
#guard !decide (PlainOrigins { program with markers := [("twice", { refs := [("o", [])] })] })
#guard ownType (.struct "Pair") && ownType (.list .int)
#guard !ownType (.struct "Holder{o}")
-- The model's own names, and a conversion.
#guard !plainCalls (printing (.call "$is" [.int 1, .int 2]))
#guard !plainCalls (printing (.call "#1,0#twice" [.int 1]))
#guard !plainCalls (printing (.unary (.cast (.int .int8)) (.int 1)))
-- A callee that the program does not declare.
#guard !plainCalls (printing (.call "thrice" [.int 1]))

end MojoGrimoireTest.Soundness.SourcePrograms
