import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Last uses at copies beside late getters (#258). The corresponding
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

end MojoGrimoireTest.Elab.CopyDrops
