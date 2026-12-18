import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Last uses at copies beside late getters (#258) and plain reads (#1540). The corresponding
`structs/copy_getter_*` programs record the pin's destructor traces.
-/

namespace MojoGrimoireTest.Elab.CopyDrops

open MojoGrimoire.Parse MojoGrimoire.Interp

private def prints (decls body out : List String) (setter := true) : Bool :=
  let w := ["struct W(ImplicitlyCopyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __getitem__(self, i: Int) -> Int:", "        print(\"get\", self.n, i)",
    "        return self.n + i"] ++
    (if setter then ["    def __setitem__(mut self, i: Int, v: Int):", "        self.n = v"] else []) ++
    ["    def __deinit__(deinit self):", "        print(\"del W\", self.n)"]
  let lines := w ++ decls ++ ["def main():", "    var x = W(1)", "    var y = W(7)"] ++
    body.map ("    " ++ ·)
  (parse ("\n".intercalate lines)).toOption.any fun prog => run prog 100000 == .finished out

private def gv := ["def gv(var w: W, k: Int) -> Int:", "    print(\"gv\", w.n, k)", "    return w.n + k"]

-- The original dies before the getter. The copy still reaches the callee.
#guard prints gv ["print(gv(y, x[0]))"] ["del W 7", "get 1 0", "del W 1", "gv 7 1", "del W 7", "8"]
#guard prints gv ["ref r = y", "print(gv(r, x[0]))"]
  ["del W 7", "get 1 0", "del W 1", "gv 7 1", "del W 7", "8"]
#guard prints ["@fieldwise_init", "struct Q(Copyable):", "    var w: W", "    var k: Int"]
  ["var q = Q(y, x[0])", "print(q.w.n, q.k)"]
  ["del W 7", "get 1 0", "del W 1", "7 1", "del W 7"]

-- A getter without a setter runs at evaluation. A transfer moves after
-- the getter, and another read of the source keeps it live.
#guard prints gv ["print(gv(y, x[0]))"] ["get 1 0", "del W 1", "del W 7", "gv 7 1", "del W 7", "8"] false
#guard prints gv ["print(gv(y^, x[0]))"] ["get 1 0", "del W 1", "gv 7 1", "del W 7", "8"]
#guard prints gv ["print(gv(y, x[0]))", "print(y.n)"]
  ["get 1 0", "del W 1", "gv 7 1", "del W 7", "8", "7", "del W 7"]
#guard prints gv ["print(gv(y, x[y.n]))"]
  ["del W 7", "get 1 7", "del W 1", "gv 7 8", "del W 7", "15"]

-- A nested getter runs before its enclosing getter. A copy between
-- getters releases the original only after the first has run.
#guard prints gv ["var z = W(8)", "print(gv(y, x[z[0]]))"]
  ["del W 7", "get 8 0", "del W 8", "get 1 8", "del W 1", "gv 7 9", "del W 7", "16"]
#guard prints gv ["var z = W(8)", "print(gv(y, x[z[y.n]]))"]
  ["del W 7", "get 8 7", "del W 8", "get 1 15", "del W 1", "gv 7 16", "del W 7", "23"]
#guard prints gv ["print(gv(y, x[y[0]]))"]
  ["get 7 0", "del W 7", "get 1 7", "del W 1", "gv 7 8", "del W 7", "15"]
#guard prints ["def gv(m: Int, var w: W, k: Int) -> Int:", "    print(\"gv\", w.n, m, k)", "    return w.n + k"]
  ["var z = W(8)", "print(gv(x[0], y, z[0]))"]
  ["get 1 0", "del W 1", "del W 7", "get 8 0", "del W 8", "gv 7 1 8", "del W 7", "15"]

-- A getter inside a literal is also read late. Recording this in the
-- suite awaits the recheck of the literal's deferred cleanup (#762).
#guard prints ["def gv(var w: W, k: Array[Int, 2]) -> Int:", "    print(\"gv\", w.n, k)", "    return w.n + k[0]"]
  ["print(gv(y, [x[0], 1]))"]
  ["del W 7", "get 1 0", "del W 1", "gv 7 [1, 1]", "del W 7", "8"]

private def iv := ["def iv(a: Int, var w: W, b: Int):", "    print(\"iv\", a, w.n, b)"]

-- The copy dies before a plain read that is written first, and a variable
-- that two plain operands read dies at the second one.
#guard prints iv ["iv(x.n, y, 0)"] ["del W 7", "del W 1", "iv 1 7 0", "del W 7"]
#guard prints iv ["var z = W(8)", "iv(x.n, z, y.n)"]
  ["del W 8", "del W 1", "del W 7", "iv 1 8 7", "del W 8"]
#guard prints ["def three(a: Int, b: Int, c: Int):", "    print(a, b, c)"] ["three(x.n, y.n, x.n)"]
  ["del W 7", "del W 1", "1 7 1"]
#guard prints iv ["iv(x.n, y, x.n)", "print(\"end\")"] ["del W 7", "del W 1", "iv 1 7 1", "del W 7", "end"]

-- A copy that another operand reads later dies there.
#guard prints iv ["iv(x.n, y, y.n)"] ["del W 1", "del W 7", "iv 1 7 7", "del W 7"]

-- A literal releases the copies before it.
#guard prints ["def lv(a: Int, var w: W, xs: List[Int]):", "    print(\"lv\", a, w.n, xs)"]
  ["var z = W(8)", "lv(x.n, y, [0, z.n])"] ["del W 7", "del W 8", "del W 1", "lv 1 7 [0, 8]", "del W 7"]

-- A literal reads its elements one by one, so what it reads last dies last,
-- in a nested literal too.
#guard prints ["def tv(var a: W, var b: W, xs: List[Int]):", "    print(\"tv\", a.n, b.n, xs)"] ["tv(x, y, [x.n, y.n])"]
  ["del W 1", "del W 7", "tv 1 7 [1, 7]", "del W 7", "del W 1"]
#guard prints ["def nv(var a: W, xs: List[List[Int]]):", "    print(\"nv\", a.n, xs)"] ["nv(x, [[y.n, 0]])"]
  ["del W 1", "del W 7", "nv 1 [[7, 0]]", "del W 1"]
-- What one reference may point into is one load, also before a literal.
#guard prints ["def pick(ref a: W, ref b: W) -> ref [a, b] W:", "    return a",
    "def cv(var a: W, xs: List[Int]):", "    print(\"cv\", a.n, xs)"] ["cv(pick(x, y), [0, 0])"]
  ["del W 7", "del W 1", "cv 1 [0, 0]", "del W 1"]

-- A reference that a call returns, read by a later getter's index, keeps the
-- copied source alive past the literal.
#guard prints ["def get(ref a: W) -> ref [a] Int:", "    return a.n",
    "def rv(var a: W, xs: List[Int], i: Int):", "    print(\"rv\", a.n, xs, i)"] ["rv(y, [0, 0], x[get(y)])"]
  ["del W 7", "get 1 7", "del W 1", "rv 7 [0, 0] 8", "del W 7"]

private def z := ["struct Z:", "    var w: W", "    def __init__(out self, n: Int):", "        self.w = W(n)",
  "    def __getitem__(ref self, i: Int) -> ref [self] W:", "        print(\"getz\", i)", "        return self.w",
  "    def __setitem__(mut self, i: Int, v: W):", "        pass",
  "    def __deinit__(deinit self):", "        print(\"del Z\")"]

-- A reference that a getter returns is copied in its turn, so a literal
-- releases it with the copies, in argument order.
#guard prints (z ++ ["def zv(var a: W, var b: W, xs: List[Int]):", "    print(\"zv\", a.n, b.n, xs)"])
  ["var q = Z(8)", "zv(q[0], y, [0, 0])"]
  ["del W 1", "getz 0", "del W 8", "del Z", "del W 7", "zv 8 7 [0, 0]", "del W 7", "del W 8"]
-- A literal reads what such a reference points into after its other elements.
#guard prints z ["var q = Z(8)", "var r = [x, q[0], x]", "print(len(r))"]
  ["del W 7", "getz 0", "del W 1", "del W 8", "del Z", "del W 1", "del W 8", "del W 1", "3"]
-- A literal loads its elements one by one, so what an element before a
-- getter last uses dies before the getter runs, where the literal stands,
-- as an argument and between two getters that return references (#1582).
#guard prints [] ["var r = [y.n, x[0]]", "print(r)"] ["del W 7", "get 1 0", "del W 1", "[7, 1]"]
#guard prints ["def lv(a: List[Int], b: List[Int]):", "    print(\"lv\", a, b)"] ["lv([y.n, x[0]], [0])"]
  ["del W 7", "get 1 0", "del W 1", "lv [7, 1] [0]"]
#guard prints z ["var q = Z(8)", "var r = [q[0], y, q[0]]", "print(len(r))"]
  ["del W 1", "getz 0", "del W 7", "getz 0", "del W 8", "del Z", "del W 8", "del W 7", "del W 8", "3"]
-- A call of a function value releases them too.
#guard prints gv ["var g = gv", "print(g(y, x[0]))"] ["del W 7", "get 1 0", "del W 1", "gv 7 1", "del W 7", "8"]

end MojoGrimoireTest.Elab.CopyDrops
