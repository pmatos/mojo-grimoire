import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of an argument that raises while the arguments of a call are
evaluated: the values that the arguments before it made die before the
error goes on, the last made first, whether it raises in a nested call,
in the getter of an index built in its turn, or in a literal built in its
turn. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/operand-order/` and `tests/sweep/raising/` record it. The
programs are parsed from text, one line per string, after the shared
declarations.
-/

namespace MojoGrimoireTest.Interp.ArgRaise

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- `D` prints its number when it is made and when it dies; the getter of
`MXR` raises past 3; `MI` and `MR` take their index `ref`; `mkint` raises
past 100. -/
private def decls : List String := [
  "struct D(Copyable, Movable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "        print(\"D\", n)",
  "    def __del__(deinit self):",
  "        print(\"del\", self.n)",
  "struct MXR(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) raises -> Int:",
  "        print(\"mxrget\", i)",
  "        if i > 3:",
  "            raise Error(\"big\")",
  "        return i",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        self.a = v",
  "struct MI(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> Int:",
  "        print(\"miget\", i)",
  "        return 0",
  "    def __setitem__(mut self, ref i: Int, v: Int):",
  "        self.a = v",
  "struct MR(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref l: List[Int]) -> Int:",
  "        print(\"mrget\", len(l))",
  "        return 0",
  "    def __setitem__(mut self, ref l: List[Int], v: Int):",
  "        self.a = v",
  "def mkd(n: Int) -> D:",
  "    return D(n)",
  "def mkint(a: Int) raises -> Int:",
  "    if a > 100:",
  "        raise Error(\"big\")",
  "    return a",
  "def d3(a: Int, b: D, c: Int):",
  "    print(\"d3\", a, b.n, c)",
  "def main() raises:",
  "    var mi = MI()",
  "    var mr = MR()",
  "    var mxr = MXR()",
  "    var k = 5"]

/-- Parses and runs the program of the declarations and the lines `ls`,
in a `try` whose handler prints the error. -/
private def caught (call : String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ["    try:", s!"        {call}", "    except e:",
    "        print(\"caught\", e)", "    print(\"end\")"]))).toOption.map (run · 100000)

#guard caught "d3(1, mkd(2), mi[mxr[k]])" ==
  some (.finished ["D 2", "mxrget 5", "del 2", "caught big", "end"])
#guard caught "d3(1, mkd(2), mr[[mxr[k]]])" ==
  some (.finished ["D 2", "mxrget 5", "del 2", "caught big", "end"])
#guard caught "d3(1, mkd(2), mkint(k * 100))" ==
  some (.finished ["D 2", "del 2", "caught big", "end"])
#guard caught "d3(1, mkd(2), mkint(k))" ==
  some (.finished ["D 2", "d3 1 2 5", "del 2", "end"])

end MojoGrimoireTest.Interp.ArgRaise
