import MojoGrimoireProofs.Check.CalleeNames
import MojoGrimoire.Core.Source
import MojoGrimoire.Elab.Program
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.Statement

/-! Which names a program can give a function, and what goes wrong with the
others: a program of the scalar fragment that uses an internal name of the
model may be accepted and yet get stuck. No text of a program has such a name. -/

namespace MojoGrimoireTest.Check.CalleeNames

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Soundness

#guard ["f", "f$1", "len", "print", "abs", "range", "String", "Tuple[Int]"].all plainName
#guard !["$is", "$misfit comb", "#0#f", "S.m", "~S.m", "$String$*="].any plainName

/-- Whether the program with the statements `body` and the functions `funs`
gets stuck, if it is a program of the scalar fragment that the checker
accepts. -/
private def getsStuck (body : List Stmt) (funs : List FunDecl := []) : Option Bool :=
  let prog : Program := { structs := [], funs := ⟨"main", [], .noneType, body, none, false⟩ :: funs, order := [] }
  if prog.funs.all scalarFun && decide prog.IsSource && (checkProgram prog).isOk then
    some (runMain (elabProgram prog) 20 matches .failed (.stuck _) _)
  else none

#guard getsStuck [.expr (.call "$is" [.call "$none" []])] == some true
#guard getsStuck [.expr (.call "$misfit comb" [.int 1, .int 2])] == some true
#guard getsStuck [.expr (.call "$number$sqrt$Int" [.int 1])] == some true
#guard getsStuck [.expr (.call "chr" [.int 1])] == some true

-- A function that the program declares is found first, whatever its name.
private def chr : FunDecl := ⟨"chr", [⟨.read, "n", .int⟩], .int, [.ret (some (.place (.var "n")))], none, false⟩
#guard getsStuck [.expr (.call "chr" [.int 1])] [chr] == some false

-- The run marks where a call's variables start with `$frame`. A parameter of
-- that name reads the first variable of `main`, here a Bool, for its Int.
private def framed (name : Name) : FunDecl :=
  ⟨"f", [⟨.read, name, .int⟩], .int, [.ret (some (.binary .add (.place (.var name)) (.int 1)))], none, false⟩
private def useFramed : List Stmt := [.decl "x" .bool (some (.bool true)), .print [.call "f" [.int 1]], .print [.place (.var "x")]]
#guard getsStuck useFramed [framed "$frame"] == some true
#guard getsStuck useFramed [framed "n"] == some false

end MojoGrimoireTest.Check.CalleeNames
