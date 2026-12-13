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
  "    var a: U",
  "@fieldwise_init",
  "struct Q(Movable):",
  "    var a: C",
  "    var b: C",
  "struct P(Movable):",
  "    var a: C",
  "    var b: C",
  "    def __init__(out self):",
  "        self.a = C(1)",
  "        self.b = C(2)",
  "    def consume(deinit self, out r: C):",
  "        print(\"in\")",
  "        r = C(3)"]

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
#guard (elabOf base "fill").map (drops xan) == some 1
#guard (elabOf base "fill").map (drops r) == some 0
#guard outcome base == some (.finished ["drop 1", "2 3", "drop 3", "drop 2"])

-- A field below a field, and a `var` parameter that is never read.
private def deeper : List String := [
  "@fieldwise_init",
  "struct V(Movable):",
  "    var w: W",
  "def fill(var y: C, mut x: V, out r: C):",
  "    x.w.a.n = C(2)",
  "    r = C(3)",
  "def main():",
  "    var x = V(W(U(C(1))))",
  "    var r = fill(C(9), x)",
  "    print(x.w.a.n.id, r.id)"]

#guard (elabOf deeper "fill").map (drops r) == some 0
#guard (elabOf deeper "fill").map (drops (.var "y")) == some 1
#guard outcome deeper == some (.finished ["drop 1", "drop 9", "2 3", "drop 3", "drop 2"])

-- A `deinit` parameter dies field by field before the body.
private def consumed : List String := [
  "def main():",
  "    var p = P()",
  "    var r = p^.consume()",
  "    print(r.id)"]

/-- The elaborated body of the method `consume` of `P`. -/
private def consumeBody : Option (List Stmt) :=
  (prog consumed).bind fun p =>
    ((elabProgram p).structs.find? (·.name == "P")).bind fun sd =>
      (sd.methods.find? (·.name == "consume")).map (·.body)

#guard consumeBody matches some (.drop (.field (.var "self") "a") ::
  .drop (.field (.var "self") "b") :: _)
#guard consumeBody.map (drops r) == some 0
#guard outcome consumed == some (.finished ["drop 1", "drop 2", "in", "3", "drop 3"])

-- The second assignment replaces a real value, which dies.
private def twice : List String := [
  "def fill(mut x: W, out r: C):",
  "    x.a.n = C(2)",
  "    r = C(3)",
  "    print(\"between\")",
  "    r = C(4)",
  "def main():",
  "    var x = W(U(C(1)))",
  "    var r = fill(x)",
  "    print(x.a.n.id, r.id)"]

#guard (elabOf twice "fill").map (drops r) == some 1
/-- The body `b` from the first assignment to `r` on. -/
private def fromAssign (b : List Stmt) : List Stmt :=
  b.dropWhile fun
    | .assign (.var "r") _ => false
    | _ => true

#guard (elabOf twice "fill").map fromAssign
  matches some (.assign (.var "r") _ :: .drop (.var "r") :: _)
#guard outcome twice == some (.finished
  ["drop 1", "drop 3", "between", "2 4", "drop 4", "drop 2"])

-- So does a part of the result that is assigned after it.
private def part : List String := [
  "def fill(mut x: W, out r: Q):",
  "    x.a.n = C(2)",
  "    r = Q(C(3), C(4))",
  "    r.a = C(5)",
  "def main():",
  "    var x = W(U(C(1)))",
  "    var r = fill(x)",
  "    print(x.a.n.id, r.a.id, r.b.id)"]

#guard (elabOf part "fill").map (drops (.field r "a")) == some 1
#guard (elabOf part "fill").map (drops r) == some 0
#guard outcome part == some (.finished
  ["drop 1", "drop 3", "2 5 4", "drop 5", "drop 4", "drop 2"])

-- With no drop of a part before it, the result is left blank too.
private def plain : List String := [
  "def fill(var x: C, out r: C):",
  "    r = C(3)",
  "def main():",
  "    var r = fill(C(9))",
  "    print(r.id)"]

#guard (elabOf plain "fill").map (drops (.var "x")) == some 1
#guard (elabOf plain "fill").map (drops r) == some 0
#guard outcome plain == some (.finished ["drop 9", "3", "drop 3"])

end MojoGrimoireTest.Elab.OutResult
