import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the element of an `Int`, `n[i]`, read late as an operand (#1582):
its base and the calls in its index are evaluated in their turn, and its
getter reads the places in its index once every operand of the operation
is evaluated, in operand order among the subscripts read late. What its
index last uses dies then. Each expected outcome is the compiler's (the
pinned nightly), as `tests/sweep/operand-order/` records it. The programs
are parsed from text, one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.IntElem

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoire.Elab

/-- The declarations every program starts with. -/
private def decls : List String := [
  "struct T(ImplicitlyCopyable):",
  "    var n: Int",
  "    var z: Int",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "        self.z = 0",
  "    def __deinit__(deinit self):",
  "        print(\"del\", self.n)",
  "struct Z(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut k: Int) -> Int:",
  "        k += 1",
  "        print(\"zget\", k)",
  "        return 0",
  "    def __setitem__(mut self, mut k: Int, v: Int):",
  "        self.a = v",
  "def peek(t: T) -> Int:",
  "    print(\"peek\", t.n)",
  "    return t.n",
  "def bump(mut k: Int) -> Int:",
  "    k += 1",
  "    print(\"bump\", k)",
  "    return k * 100",
  "def grow(mut xs: List[Int]) -> Int:",
  "    xs.append(9)",
  "    return 0",
  "def show(a: Int, b: Int):",
  "    print(a, b)",
  "@fieldwise_init",
  "struct H(Movable):",
  "    var n: Int",
  "struct R(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut k: Int) -> Int:",
  "        k += 1",
  "        print(\"get\", k)",
  "        return k * 10",
  "    def __setitem__(mut self, mut k: Int, v: Int):",
  "        self.a = v",
  "struct S(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        return 0",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        self.a = v"]

/-- Parses a `main` whose body is the lines `ls`, after the declarations. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

/-- The checker's verdict on a program. -/
private def rejection (p : Program) : Option CheckError :=
  match checkProgram p with
  | .error r => some r.error
  | .ok () => none

/-- The elaborated statement at `k` of the body of a `main` whose body is
the lines `ls`. -/
private def elabAt (ls : List String) (k : Nat) : Option Stmt :=
  (prog ls).bind fun p => (findFun (elabProgram p) "main").bind (·.body[k]?)

private def ts : List String := ["    var t1 = T(1)", "    var t2 = T(2)", "    var n = 7"]

-- The getter of `n[t1.z]` reads `t1.z` once `peek(t2)` has run, so `t1`
-- dies after `t2`, which `peek` last uses.
#guard inMain (ts ++ ["    show(n[t1.z], peek(t2))", "    print(\"end\")"]) ==
  some (.finished ["peek 2", "del 2", "del 1", "7 2", "end"])

-- Elaboration marks the element and destroys `t1` once its getter has read
-- the element, with `n`, which its base last uses (#1592); the elaborated
-- program checks as the source does.
#guard elabAt (ts ++ ["    show(n[t1.z], peek(t2))"]) 3 ==
  some (.expr (.call "show" [
    .withDrops (.place (.index (.var "n") (.place (.field (.var "t1") "z")))) [] [] [.var "n", .var "t1"],
    .withDrops (.call "peek" [.place (.var "t2")]) [] [] [.var "t2"]]))
#guard (prog (ts ++ ["    show(n[t1.z], peek(t2))"])).map (rejection ∘ elabProgram) == some none

-- Under a unary operator the element is read where it stands: `t1` dies
-- before `peek` runs.
#guard inMain (ts ++ ["    show(-n[t1.z], peek(t2))", "    print(\"end\")"]) ==
  some (.finished ["del 1", "peek 2", "del 2", "-7 2", "end"])

-- The call in the index runs in its turn, before the calls after it; the
-- getter of `z[k]` in the index is called when the element is read.
#guard inMain ["    var k = 1", "    var n = 7", "    var z = Z()",
    "    show(n[z[k]], bump(k))", "    print(\"k\", k)"] ==
  some (.finished ["bump 2", "zget 3", "7 200", "k 3"])
#guard inMain ["    var k = 1", "    var n = 7", "    var z = Z()",
    "    print(n[z[k]] + bump(k))", "    print(\"k\", k)"] ==
  some (.finished ["bump 2", "zget 3", "207", "k 3"])

-- So does an element through a field or a list element, of a function
-- value, of `range` and of a list method.
private def zk : List String := ["    var k = 1", "    var n = 7", "    var z = Z()"]
#guard inMain (zk ++ ["    var h = H(7)", "    show(h.n[z[k]], bump(k))"]) ==
  some (.finished ["bump 2", "zget 3", "7 200"])
#guard inMain (zk ++ ["    var ys: List[Int] = [7]", "    show(ys[0][z[k]], bump(k))"]) ==
  some (.finished ["bump 2", "zget 3", "7 200"])
#guard inMain (zk ++ ["    var g = show", "    g(n[z[k]], bump(k))"]) ==
  some (.finished ["bump 2", "zget 3", "7 200"])
#guard inMain (zk ++ ["    for j in range(n[z[k]], bump(k)):", "        pass",
    "    print(\"k\", k)"]) == some (.finished ["bump 2", "zget 3", "k 3"])
#guard inMain (zk ++ ["    var ys: List[Int] = [1, 2]", "    n = 0", "    ys.insert(n[z[k]], bump(k))",
    "    print(len(ys))"]) == some (.finished ["bump 2", "zget 3", "3"])
-- An operator is an operation of its own: it reads its element before the
-- later arguments of the call are evaluated.
#guard inMain (zk ++ ["    for j in range(n[z[k]] - 4, bump(k)):", "        pass",
    "    print(\"k\", k)"]) == some (.finished ["zget 2", "bump 3", "k 3"])
#guard inMain (zk ++ ["    var ys: List[Int] = [1, 2]", "    ys.insert(n[z[k]] - 7, bump(k))",
    "    print(len(ys))"]) == some (.finished ["zget 2", "bump 3", "3"])

-- An element read late reads its index after a later operand changed the
-- list that the index reads: the reference into it is invalidated.
#guard (inMain ["    var n = 7", "    var xs: List[Int] = [0]",
    "    show(n[xs[0]], grow(xs))"]).any
  (· matches .rejected ⟨_, .invalidatedReference _⟩)
#guard (inMain ["    var n = 7", "    var xs: List[Int] = [0]",
    "    print(n[xs[0]], grow(xs))"]).any
  (· matches .rejected ⟨_, .invalidatedReference _⟩)

#guard (inMain ["    var n = 7", "    var xs: List[Int] = [0]",
    "    for j in range(n[xs[0]], grow(xs)):", "        pass"]).any
  (· matches .rejected ⟨_, .invalidatedReference _⟩)
#guard (inMain ["    var n = 7", "    var xs: List[Int] = [0]", "    var ys: List[Int] = [1]",
    "    ys.insert(n[xs[0]], grow(xs))"]).any
  (· matches .rejected ⟨_, .invalidatedReference _⟩)

-- The elements of a literal that stands are read in their turn.
#guard inMain ["    var n = 7", "    var xs: List[Int] = [0]",
    "    var ys: List[Int] = [n[xs[0]], grow(xs)]", "    print(len(ys))"] ==
  some (.finished ["2"])

-- The index of an element read late is itself an operand of its getter:
-- an element of an `Int` there is read late too.
#guard inMain (zk ++ ["    n = 0", "    show(n[n[z[k]]], bump(k))"]) ==
  some (.finished ["bump 2", "zget 3", "0 200"])
#guard inMain (ts ++ ["    var m = 0", "    show(n[m[t1.z]], peek(t2))", "    print(\"end\")"]) ==
  some (.finished ["peek 2", "del 2", "del 1", "7 2", "end"])

-- What a getter in the index destroys is not read again: the explicit form
-- of a program whose index's own element destroys `t1` checks.
#guard (prog ["    var t1 = T(1)", "    var n = 7", "    var m = 0", "    print(n[m[t1.z]])"]).map
  (rejection ∘ elabProgram) == some none
#guard (prog (ts ++ ["    var m = 0", "    show(n[m[t1.z]], peek(t2))"])).map
  (rejection ∘ elabProgram) == some none
#guard (prog (zk ++ ["    show(n[z[k]], bump(k))", "    print(k)"])).map (rejection ∘ elabProgram) ==
  some none

-- The value that a subscript assignment assigns is evaluated where it
-- stands, after the index: the getter in its own index is called then.
#guard inMain (zk ++ ["    var r = R()", "    var s = S()", "    s[r[k]] = n[z[k]]",
    "    print(\"k\", k, s.a)"]) == some (.finished ["zget 2", "get 3", "k 3 7"])

-- A literal of one `Int` on the left of an operator is built once a getter
-- on the right has been called, unlike its element alone.
#guard inMain (zk ++ ["    var r = R()", "    print([r[k]] + n[z[k]])"]) ==
  some (.finished ["zget 2", "get 3", "37"])
#guard inMain (zk ++ ["    var r = R()", "    print(r[k] + n[z[k]])"]) ==
  some (.finished ["get 2", "zget 3", "27"])
#guard inMain (zk ++ ["    var r = R()", "    print([n[z[k]]] + r[k])"]) ==
  some (.finished ["get 2", "zget 3", "27"])

-- Under a unary operator it is read in its turn, before the list changes.
#guard inMain ["    var n = 7", "    var xs: List[Int] = [0]",
    "    show(-n[xs[0]], grow(xs))"] == some (.finished ["-7 0"])

end MojoGrimoireTest.Elab.IntElem
