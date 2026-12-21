import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the references that a late getter invalidates in the steps of
its operation (#1582, #1463). A getter whose `__getitem__` takes a place
`mut` changes it when it is called: when the operation loads its
operands, or, passed `mut`, when it reads them, in operand order. That
change invalidates a reference into an element of the list that it holds,
located before and still in use then: one that is copied first, or read
by value first, is not in use any more. Each expected outcome is the
compiler's (the pinned nightly) on the same program, and a program it
accepts must also be accepted once elaborated.
-/

namespace MojoGrimoireTest.Check.GetterSteps

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `M`'s getter appends to the list it takes `mut`, and `MA`'s setter does
too; `MR`'s getter takes its list `ref`, `MRR`'s by value and `MI`'s an
`Int` `ref`; `MT`'s getter appends to a list of a register-passable
struct, and `MLV`'s takes its list `var`. `MA1`, `MA2`, `MA3` and `MLB`
take their index with another
convention in their getter than in their setter, and `MIP`'s getter takes
an `Int` by value. `GM`'s getter appends its index to a list of its own,
which it takes `mut`. The functions print their arguments, `inca`, `incb` and
`mixv` change the one they take `mut`, and `idr` returns the reference it
takes. -/

private def decls : List String := [
  "struct M(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut xs: List[Int]) -> Int:",
  "        xs.append(1)",
  "        print(\"get\", len(xs))",
  "        return 0",
  "    def __setitem__(mut self, mut xs: List[Int], v: Int):",
  "        print(\"set\", v)",
  "        self.a = v",
  "struct MA(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut xs: List[Int]) -> Int:",
  "        xs.append(1)",
  "        print(\"aget\", len(xs))",
  "        return 0",
  "    def __setitem__(mut self, mut xs: List[Int], v: Int):",
  "        xs.append(2)",
  "        print(\"aset\", v, len(xs))",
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
  "struct MI(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> Int:",
  "        print(\"miget\", i)",
  "        return 0",
  "    def __setitem__(mut self, ref i: Int, v: Int):",
  "        self.a = v",
  "struct MRR(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, l: List[Int]) -> Int:",
  "        print(\"mrrget\", len(l))",
  "        return 0",
  "    def __setitem__(mut self, l: List[Int], v: Int):",
  "        self.a = v",
  "struct MA1(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> Int:",
  "        return i",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        print(\"ma1set\", i, v)",
  "        self.a = v",
  "struct MA2(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        return i",
  "    def __setitem__(mut self, ref i: Int, v: Int):",
  "        print(\"ma2set\", i, v)",
  "        self.a = v",
  "struct MA3(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, var i: Int) -> Int:",
  "        return i",
  "    def __setitem__(mut self, ref i: Int, v: Int):",
  "        self.a = v",
  "struct MLB(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref l: List[Int]) -> Int:",
  "        return 0",
  "    def __setitem__(mut self, l: List[Int], v: Int):",
  "        print(\"mlbset\", v, len(l))",
  "        self.a = v",
  "struct MLV(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, var l: List[Int]) -> Int:",
  "        print(\"mlvget\", len(l))",
  "        return 0",
  "    def __setitem__(mut self, ref l: List[Int], v: Int):",
  "        self.a = v",
  "struct GM(Movable):",
  "    var l: List[Int]",
  "    def __init__(out self):",
  "        self.l = [5]",
  "    def __getitem__(mut self, mut i: Int) -> Int:",
  "        self.l.append(i)",
  "        i += 1",
  "        print(\"gmget\", len(self.l), i)",
  "        return i",
  "    def __setitem__(mut self, mut i: Int, v: Int):",
  "        self.l[0] = v",
  "struct MIP(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        print(\"mipget\", i)",
  "        return i",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        self.a = v",
  "struct T(TrivialRegisterPassable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "struct MT(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut ts: List[T]) -> Int:",
  "        ts.append(T(9))",
  "        print(\"tget\", len(ts))",
  "        return 0",
  "    def __setitem__(mut self, mut ts: List[T], v: Int):",
  "        self.a = v",
  "struct G(Movable):",
  "    var l: List[Int]",
  "    def __init__(out self):",
  "        self.l = [5]",
  "    def __getitem__(mut self, i: Int) -> Int:",
  "        self.l.append(i)",
  "        print(\"gget\", len(self.l))",
  "        return i",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        self.l[0] = v",
  "struct MX(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> Int:",
  "        print(\"mxget\", i)",
  "        return i",
  "    def __setitem__(mut self, mut i: Int, v: Int):",
  "        print(\"mxset\", i, v)",
  "        self.a = v",
  "def two(a: Int, b: Int):",
  "    print(a, b)",
  "def eatv(var a: Int, var b: Int):",
  "    print(a, b)",
  "def inca(mut a: Int, b: Int):",
  "    a += b",
  "    print(a, b)",
  "def incb(a: Int, mut b: Int):",
  "    b += a",
  "    print(a, b)",
  "def mixv(mut a: Int, var b: Int):",
  "    a += b",
  "    print(a, b)",
  "def inct(a: T, mut b: Int):",
  "    print(a.n, b)",
  "def lst(a: Int, b: List[Int]):",
  "    print(a, b)",
  "def lst2(b: List[Int], a: Int):",
  "    print(b, a)",
  "def f(a: Int) -> Int:",
  "    return a",
  "def idr(ref x: Int) -> ref[x] Int:",
  "    return x",
  "def main():",
  "    var m = M()",
  "    var ma = MA()",
  "    var mr = MR()",
  "    var mi = MI()",
  "    var mrr = MRR()",
  "    var ma1 = MA1()",
  "    var ma2 = MA2()",
  "    var ma3 = MA3()",
  "    var mlb = MLB()",
  "    var mip = MIP()",
  "    var mlv = MLV()",
  "    var gm = GM()",
  "    var mt = MT()",
  "    var g = G()",
  "    var mx = MX()",
  "    var k = 5",
  "    var xs: List[Int] = [3]",
  "    var ys: List[Int] = [4, 6]",
  "    var ts: List[T] = [T(1)]"]


/-- The program of the declarations and the lines `ls`, which prints the
lengths of the lists last. -/
private def source (ls : List String) : String :=
  "\n".intercalate (decls ++ ls.map ("    " ++ ·) ++ ["    print(len(xs), len(ys), len(ts))"])

/-- The outcome of the program of the lines `ls`. -/
private def runOf (ls : List String) : Option Outcome :=
  (parse (source ls)).toOption.map (run · 100000)

/-- Whether the program of the lines `ls` is rejected as
`invalidatedReference`. -/
private def invalidated (ls : List String) : Bool :=
  (runOf ls).any (· matches .rejected ⟨_, .invalidatedReference _⟩)

/-- Whether the program of the lines `ls` is rejected as `noMatchingInit`. -/
private def noMatch (ls : List String) : Bool :=
  (runOf ls).any (· matches .rejected ⟨_, .noMatchingInit _⟩)

/-- Whether the program of the lines `ls` is rejected as `immutablePlace`. -/
private def immutable (ls : List String) : Bool :=
  (runOf ls).any (· matches .rejected ⟨_, .immutablePlace _⟩)

/-- Whether the program of the lines `ls` prints `out`, and is accepted
again once elaborated (`checkElaborated`). -/
private def accepts (ls out : List String) : Bool :=
  runOf ls == some (.finished out) &&
  match parseSubset (source ls) with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir => (checkElaborated ir).isOk


-- A reference copied for a `var` parameter, or read by value, before the
-- getter runs is not in use any more; one copied or read after it is.
#guard accepts ["eatv(xs[0], m[xs])"]
  ["get 2", "3 0", "2 2 1"]
#guard invalidated ["eatv(m[xs], xs[0])"]
#guard accepts ["incb(xs[0], m[xs])"]
  ["get 2", "3 3", "set 3", "2 2 1"]
#guard invalidated ["inca(m[xs], xs[0])"]
#guard accepts ["mixv(m[xs], xs[0])"]
  ["get 2", "3 3", "set 3", "2 2 1"]
#guard accepts ["inct(ts[0], mt[ts])"]
  ["tget 2", "1 0", "1 2 2"]

-- A literal operand is built in its turn, from its elements in their order.
#guard accepts ["lst2([xs[0]], m[xs])"]
  ["get 2", "[3] 0", "2 2 1"]
#guard invalidated ["lst(m[xs], [xs[0]])"]
#guard invalidated ["print([m[xs], xs[0]])"]
#guard accepts ["print([xs[0], m[xs]])"]
  ["get 2", "[3, 0]", "2 2 1"]
#guard accepts ["lst(1, [xs[0], m[xs]])"]
  ["get 2", "1 [3, 0]", "2 2 1"]
#guard invalidated ["print([xs[0], m[xs], xs[0]])"]
#guard invalidated ["xs.extend([m[xs], xs[0]])"]

-- The same holds for an operator, a comparison, `String` and `op=`
-- through a setter, but not for `s[I] = V`, whose setter runs last.
#guard invalidated ["print(m[xs] + xs[0])"]
#guard invalidated ["print(xs[0] == m[xs])"]
#guard invalidated ["print(String(m[xs], xs[0]))"]
#guard invalidated ["ma[xs] += xs[0]"]
#guard accepts ["ma[xs] = xs[0]"]
  ["aset 3 2", "2 2 1"]

-- A nested call runs before the operands are loaded, in the order of the
-- text: it invalidates a reference located before it, but not after.
#guard accepts ["two(f(m[xs]), xs[0])"]
  ["get 2", "0 3", "2 2 1"]
#guard invalidated ["two(xs[0], f(m[xs]))"]

-- A reference bound with `ref` is invalidated for its later uses, and in
-- the operation itself while it is in use.
#guard invalidated ["ref r = xs[0]", "two(m[xs], 1)", "print(r)"]
#guard accepts ["ref r = xs[0]", "eatv(r, m[xs])"]
  ["get 2", "3 0", "2 2 1"]
#guard invalidated ["ref r = xs[0]", "two(r, m[xs])"]

-- A reference into another list stays valid; `range` and a list's method
-- take their operands in the same steps.
#guard accepts ["two(m[xs], ys[0])"]
  ["get 2", "0 4", "2 2 1"]
#guard invalidated ["for i in range(m[xs], xs[0]):", "    print(i)"]
#guard accepts ["ys.append(m[xs])", "print(ys)"]
  ["get 2", "[4, 6, 0]", "2 3 1"]

-- `len` takes its literal in the same steps, and is a nested call of an
-- enclosing operation.
#guard invalidated ["print(len([m[xs], xs[0]]))"]
#guard accepts ["print(len([xs[0], m[xs]]))"]
  ["get 2", "2", "2 2 1"]
#guard invalidated ["two(xs[0], len([m[xs]]))"]
#guard accepts ["two(len([m[xs]]), xs[0])"]
  ["get 2", "1 3", "2 2 1"]

-- A late getter in a literal passed `ref` as the index of another late
-- getter is called with it, and its change is made once the operation is
-- done, in a loop's body and a branch too.
#guard invalidated ["two(ys[0], mr[[m[ys]]])"]
#guard invalidated ["ref r = ys[0]", "two(r, mr[[m[ys]]])"]
#guard invalidated ["ref r = ys[0]", "for _ in range(2):", "    print(r)", "    two(1, mr[[m[ys]]])"]
#guard invalidated ["ref r = ys[0]", "if len(xs) > 5:", "    print(1)", "else:", "    two(1, mr[[m[ys]]])", "print(r)"]

-- A literal passed `ref` as the index of a late getter is built in its
-- turn, with the getters among its elements, before the operands after it
-- are located, and makes its changes then, which a reference located
-- before it or bound before the operation sees.
#guard accepts ["two(mr[[m[ys]]], ys[0])"]
  ["get 3", "mrget 1", "0 4", "1 3 1"]
#guard accepts ["print(mr[[m[ys]]], ys[0])"]
  ["get 3", "mrget 1", "0 4", "1 3 1"]
#guard accepts ["print(mr[[m[ys]]] + ys[0])"]
  ["get 3", "mrget 1", "4", "1 3 1"]
#guard accepts ["two(mr[[1, m[ys]]], ys[0])"]
  ["get 3", "mrget 2", "0 4", "1 3 1"]
#guard accepts ["two(mr[[mr[[m[ys]]]]], ys[0])"]
  ["get 3", "mrget 1", "mrget 1", "0 4", "1 3 1"]
#guard accepts ["for i in range(mr[[m[ys]]], ys[0]):", "    print(i)"]
  ["get 3", "mrget 1", "0", "1", "2", "3", "1 3 1"]
#guard invalidated ["incb(ys[0], mr[[m[ys]]])"]
#guard invalidated ["ref r = ys[0]", "two(mr[[m[ys]]], r)"]
#guard invalidated ["ref r = ys[0]", "print(mr[[m[ys]]] + r)"]
#guard accepts ["two(mr[[ys[0], m[ys]]], 1)"]
  ["get 3", "mrget 2", "0 1", "1 3 1"]
#guard invalidated ["two(mr[[m[ys], ys[0]]], 1)"]
#guard accepts ["ref r = ys[0]", "two(mr[[r, m[ys]]], 1)"]
  ["get 3", "mrget 2", "0 1", "1 3 1"]

-- A literal passed `ref` as the index of `s[I] = V` is built in its turn,
-- before the value; one passed by value, or to a setter called by name, is
-- not. A literal of one `Int` passed `ref` to a late getter is copied in
-- its turn too, and is not in use when the getters before it are called;
-- a place passed so is.
#guard accepts ["mr[[m[ys]]] = ys[1]"]
  ["get 3", "1 3 1"]
#guard accepts ["mr[[m[ys]]] = ys[0]"]
  ["get 3", "1 3 1"]
#guard accepts ["for _ in range(2):", "    mr[[m[ys]]] = ys[0]"]
  ["get 3", "get 4", "1 4 1"]
#guard accepts ["if len(xs) > 5:", "    print(1)", "else:", "    mr[[m[ys]]] = ys[1]"]
  ["get 3", "1 3 1"]
#guard invalidated ["mrr[[m[ys]]] = ys[0]"]
#guard invalidated ["mr.__setitem__([m[ys]], ys[1])"]
#guard accepts ["two(m[ys], mi[[ys[0]]])"]
  ["get 3", "miget 4", "0 0", "1 3 1"]
#guard accepts ["print(m[ys], mi[[ys[0]]])"]
  ["get 3", "miget 4", "0 0", "1 3 1"]
#guard accepts ["print(m[ys] + mi[[ys[0]]])"]
  ["get 3", "miget 4", "0", "1 3 1"]
#guard invalidated ["two(m[xs], mi[xs[0]])"]
#guard accepts ["mr[[ys[1], m[ys]]] = ys[0]"]
  ["get 3", "1 3 1"]
#guard accepts ["mr[[ys[0]]] = mr[[m[ys]]]"]
  ["get 3", "mrget 1", "1 3 1"]
#guard accepts ["inca(mi[[ys[0]]], m[ys])"]
  ["get 3", "miget 4", "0 0", "1 3 1"]

-- `s[I] = V` builds a literal index in its turn when its getter takes the
-- index `ref`, whatever its setter takes, and only then.
#guard accepts ["mlb[[m[ys]]] = ys[1]"]
  ["get 3", "mlbset 6 1", "1 3 1"]
#guard accepts ["mlb[[m[ys]]] = ys[0]"]
  ["get 3", "mlbset 4 1", "1 3 1"]
#guard accepts ["if len(xs) > 5:", "    print(1)", "else:", "    mlb[[m[ys]]] = ys[1]"]
  ["get 3", "mlbset 6 1", "1 3 1"]
#guard accepts ["ma1[[ys[0]]] = m[ys]"]
  ["get 3", "ma1set 4 0", "1 3 1"]
#guard accepts ["mlb[[ys[0]]] = m[ys]"]
  ["get 3", "mlbset 0 1", "1 3 1"]
#guard invalidated ["ma2[[ys[0]]] = m[ys]"]
#guard invalidated ["ma3[[ys[0]]] = m[ys]"]
#guard invalidated ["ref r = ys[0]", "ma2[[r]] = m[ys]"]
#guard invalidated ["for _ in range(2):", "    ma2[[ys[0]]] = m[ys]"]

-- A call that returns a reference, passed `ref` as the index of a late
-- getter, is in use while the getters before it are called, as a place is.
#guard invalidated ["two(m[ys], mi[idr(ys[0])])"]
#guard invalidated ["print(m[ys], mi[idr(ys[0])])"]
#guard invalidated ["two(m[ys], mip[idr(ys[0])])"]

-- A literal that a late getter takes by value is built when the getter is
-- called, and reads its elements then: a getter called before invalidates
-- them. A getter in the index of `s[I] = V` whose getter takes it `ref` is
-- called in its turn, before the value is located.
#guard invalidated ["two(m[ys], mrr[[ys[0]]])"]
#guard invalidated ["two(m[ys], mrr[[ys[0], m[ys]]])"]
#guard invalidated ["two(m[ys], mlv[[ys[0]]])"]
#guard invalidated ["two(mrr[[m[ys]]], ys[0])"]
#guard accepts ["ma1[m[ys]] = ys[0]"]
  ["get 3", "ma1set 0 4", "1 3 1"]
#guard invalidated ["mip[m[ys]] = ys[0]"]

-- The index of a getter passed `mut` and stored back is read again once
-- the enclosing getter has made its changes.
#guard invalidated ["print(gm[mip[gm.l[0]]])"]
#guard invalidated ["two(gm[mip[gm.l[0]]], 1)"]
#guard invalidated ["var r = gm[mip[gm.l[0]]]", "print(r)"]

-- A late getter taken `ref` as an index is called in its turn, before a
-- later operand calls its own getters, and a literal so taken is built
-- then: its references are not in use any more.
#guard accepts ["two(mi[g[ys[0]]], f(m[ys]))"]
  ["gget 2", "get 3", "miget 4", "0 0", "1 3 1"]
#guard accepts ["two(mi[[g[ys[0]]]], f(m[ys]))"]
  ["gget 2", "get 3", "miget 4", "0 0", "1 3 1"]
#guard accepts ["print(mi[g[ys[0]]], f(m[ys]))"]
  ["gget 2", "get 3", "miget 4", "0 0", "1 3 1"]
#guard accepts ["two(m[ys], ma1[m[ys]])"]
  ["get 3", "get 4", "0 0", "1 4 1"]
#guard accepts ["two(m[ys], mr[[m[ys]]])"]
  ["get 3", "get 4", "mrget 1", "0 0", "1 4 1"]
#guard accepts ["ma1[m[ys]] = m[ys]"]
  ["get 3", "get 4", "ma1set 0 0", "1 4 1"]

-- A literal taken otherwise as an index is built when its getter is
-- called, so the references of its elements are in use until then.
#guard invalidated ["two(mrr[[ys[0]]], f(m[ys]))"]
#guard invalidated ["two(mlv[[ys[0]]], f(m[ys]))"]

-- An index that a getter takes `ref` is built into a value of its own,
-- which a setter that takes it `mut` cannot change.
#guard immutable ["mx[m[ys]] = 1"]
#guard immutable ["mx[m[ys]] = ys[0]"]

-- A literal taken as an `Int`, by `range` or a function, reads its
-- elements once its getters are called; one before the getter is read
-- before it.
#guard invalidated ["for i in range(1, [xs[0], m[xs]]):", "    print(i)"]
#guard invalidated ["two(1, [m[xs], xs[0]])"]
#guard noMatch ["for i in range([xs[0], 1], m[xs]):", "    print(i)"]

-- The getter in the index of an element of an `Int` is called when the
-- element is loaded.
#guard invalidated ["two(k[m[xs]], xs[0])"]
#guard invalidated ["two(xs[0], k[m[xs]])"]

end MojoGrimoireTest.Check.GetterSteps
