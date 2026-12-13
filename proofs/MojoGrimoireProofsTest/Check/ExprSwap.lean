import MojoGrimoireProofs.Check.ElaborationSwapExpr
import MojoGrimoire.Parse.Subset

/-!
Whole programs with releases around expressions, which the source check
accepts and the recheck of the explicit program accepts too (#38). Each
source puts a release around one form: a list literal, a call, a binary
operation, a short-circuit with a release around its right operand and
another around the whole operation, and a literal with a release passed
to `len`, which `len` then types as any other list operand.
-/

namespace MojoGrimoireTest.Check.ExprSwap

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

/-- The source passes `checkSource` and its elaboration passes
`checkElaborated`. -/
private def rechecks (src : String) : Bool :=
  match parseSubset src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir => (checkElaborated ir).isOk

/-- The body of `main` in the elaborated program. -/
private def mainBody (src : String) : List Stmt :=
  match parseSubset src with
  | .error _ => []
  | .ok p => ((elabProgram p).funs.find? (·.name == "main")).elim [] (·.body)

/-- Some statement of `main` in the elaborated program satisfies `test`. -/
private def anyStmt (src : String) (test : Stmt → Bool) : Bool := (mainBody src).any test

private def header : String :=
  "@fieldwise_init\nstruct P(Copyable):\n    var x: Int\n\n" ++
  "def add(a: Int, b: Int) -> Int:\n    return a + b\n\n"

private def literal : String :=
  header ++ "def main():\n    var p = P(1)\n    var l = [p.x, 3]\n    print(len(l))\n"

private def call : String :=
  header ++ "def main():\n    var p = P(1)\n    var q = P(2)\n    print(add(p.x, q.x))\n"

private def binary : String :=
  header ++ "def main():\n    var p = P(1)\n    var q = P(2)\n    print(p.x + q.x)\n"

private def shortCircuit : String :=
  header ++ "def main():\n    var p = P(1)\n    var b = True\n    if b and p.x > 0:\n        print(1)\n"

private def lenOfLiteral : String :=
  header ++ "def main():\n    var p = P(1)\n    print(len([p.x, 2]))\n"

#guard anyStmt literal fun | .decl "l" _ (some (.withDrops (.list ..) [.var "p"] [] [])) => true | _ => false
#guard rechecks literal
#guard anyStmt call fun | .print [.withDrops (.call "add" _) [.var "p", .var "q"] [] []] => true | _ => false
#guard rechecks call
#guard anyStmt binary fun | .print [.withDrops (.binary .add ..) [.var "p", .var "q"] [] []] => true | _ => false
#guard rechecks binary
#guard anyStmt shortCircuit fun
  | .ifElse (.withDrops (.binary .and _ (.withDrops (.binary ..) [.var "p"] [] [])) [] [] [.var "p"]) .. => true
  | _ => false
#guard rechecks shortCircuit
#guard anyStmt lenOfLiteral fun
  | .print [.call "len" [.withDrops (.list ..) [.var "p"] [] []]] => true
  | _ => false
#guard rechecks lenOfLiteral

end MojoGrimoireTest.Check.ExprSwap
