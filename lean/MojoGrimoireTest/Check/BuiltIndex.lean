import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Driver.Main

/-!
Tests of an index that a late getter takes `ref` and builds in its turn
into a value of its own: a setter that takes it `mut` cannot change it,
what it reads dies once it is built when nothing reads it later, and the
index of an element of an `Int` passed `mut`, which is read again when
the element is stored back, still uses what it reads when the getter in
it changes its places. Each expected outcome is the compiler's (the
pinned nightly), as `tests/sweep/operand-order/` records it. The programs
are parsed from text, one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Check.BuiltIndex

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `D` prints its number when it is made and when it dies; the getters of
`MX` and `MXL` take their index `ref` and their setters `mut`; that of
`MD` takes a `D` `ref`, and that of `GDD` makes a `D`; that of `GL` takes
`self` `mut` and changes its list. -/
private def decls : List String := [
  "struct D(Copyable, Movable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "        print(\"D\", n)",
  "    def __del__(deinit self):",
  "        print(\"del\", self.n)",
  "struct MX(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> Int:",
  "        return i",
  "    def __setitem__(mut self, mut i: Int, v: Int):",
  "        i += 100",
  "        self.a = v",
  "struct MXL(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref l: List[Int]) -> Int:",
  "        return len(l)",
  "    def __setitem__(mut self, mut l: List[Int], v: Int):",
  "        l.append(v)",
  "        self.a = v",
  "struct MIP(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        return i",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        self.a = v",
  "struct MD(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref d: D) -> Int:",
  "        print(\"mdget\", d.n)",
  "        return d.n",
  "    def __setitem__(mut self, ref d: D, v: Int):",
  "        self.a = v",
  "struct GDD(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, d: D) -> D:",
  "        print(\"gddget\", d.n)",
  "        return D(d.n + 10)",
  "    def __setitem__(mut self, d: D, v: D):",
  "        self.a = v.n",
  "struct GL(Movable):",
  "    var l: List[Int]",
  "    def __init__(out self):",
  "        self.l = [5]",
  "    def __getitem__(mut self, i: Int) -> Int:",
  "        self.l.append(i)",
  "        print(\"glget\", len(self.l))",
  "        return 0",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        self.l[0] = v",
  "def inca(mut a: Int, b: Int):",
  "    a += b",
  "    print(a, b)",
  "def two(a: Int, b: Int):",
  "    print(a, b)",
  "def peek(d: D) -> Int:",
  "    print(\"peek\", d.n)",
  "    return d.n",
  "def main():",
  "    var mx = MX()",
  "    var mxl = MXL()",
  "    var mip = MIP()",
  "    var md = MD()",
  "    var gdd = GDD()",
  "    var gl = GL()",
  "    var k = 5"]

/-- Runs the program of the declarations and the lines `ls`. -/
private def runOf (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls.map ("    " ++ ·)))).toOption.map (run · 100000)

/-- Whether the program of the lines `ls` is rejected with `p`. -/
private def rejects (p : CheckError → Bool) (ls : List String) : Bool :=
  (runOf ls).any fun | .rejected ⟨_, e⟩ => p e | _ => false

-- A setter that takes `mut` an index that its getter builds is passed a
-- temporary.
#guard rejects (· matches .immutablePlace _) ["inca(mx[mip[k]], 2)", "print(k)"]
#guard rejects (· matches .immutablePlace _) ["inca(mxl[[1]], 1)", "print(k)"]

-- The index of an element of an `Int` stored back is read again then.
#guard rejects (· matches .invalidatedReference _) ["inca(k[gl[gl.l[0]]], 1)", "print(k, len(gl.l))"]

-- What a built index reads dies at its last use.
#guard runOf ["var dv = D(4)", "two(md[gdd[dv]], peek(dv))", "print(\"end\")"] ==
  some (.finished ["D 4", "gddget 4", "D 14", "peek 4", "del 4", "mdget 14", "del 14", "14 4", "end"])
#guard runOf ["var dv = D(4)", "two(md[dv], md[gdd[dv]])", "print(\"end\")"] ==
  some (.finished ["D 4", "gddget 4", "D 14", "mdget 4", "del 4", "mdget 14", "del 14", "4 14", "end"])

end MojoGrimoireTest.Check.BuiltIndex
