import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the entry drop of an `out` result (#1193). The result holds no value
on entry, so nothing destroys it before the body, also when parts of other
values die there. Those parts still die, in their order. Each expected outcome
is the compiler's. The programs are parsed from text, one line per string,
after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.OutResult

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoire.Elab

/-- The declarations every program starts with. -/
private def decls : List String := [
  "@fieldwise_init",
  "struct C(Movable):",
  "    var id: Int",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.id)",
  "@fieldwise_init",
  "struct U(Movable):",
  "    var n: C",
  "@fieldwise_init",
  "struct W(Movable):",
  "    var a: U"]

/-- Parses the shared declarations followed by the lines `ls`. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ ls))).toOption

/-- Parses, checks and runs the lines `ls`. -/
private def outcome (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

/-- The elaborated body of the function `f` among the lines `ls`. -/
private def elabOf (ls : List String) (f : Name) : Option (List Stmt) :=
  (prog ls).bind fun p => (findFun (elabProgram p) f).map (·.body)

/-- How many statements of `b` are a drop of `p`. -/
private def drops (p : Place) (b : List Stmt) : Nat :=
  b.countP fun
    | .drop q => q == p
    | _ => false

private def r : Place := .var "r"
private def xan : Place := .field (.field (.var "x") "a") "n"

private def base : List String := [
  "def fill(mut x: W, out r: C):",
  "    x.a.n = C(2)",
  "    r = C(3)",
  "def main():",
  "    var x = W(U(C(1)))",
  "    var r = fill(x)",
  "    print(x.a.n.id, r.id)"]

-- The field's old value dies before the body. The blank `r` is not destroyed.
#guard elabOf base "fill" matches some (.drop (.field (.field (.var "x") "a") "n") :: .assign .. :: _)
#guard (elabOf base "fill").map (drops r) == some 0
#guard outcome base == some (.finished ["drop 1", "2 3", "drop 3", "drop 2"])

end MojoGrimoireTest.Elab.OutResult
