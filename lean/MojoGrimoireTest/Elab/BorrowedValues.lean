import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of values that a call or a closure borrows (#1594): what holds the argument of a generic function lives until
the call returns (`MojoGrimoire.Elab.isLent`), what a closure captured by reference is a `ref` variable in its
body (`MojoGrimoire.Elab.bodyEnv`), and `or` copies what a returned reference refers to
(`MojoGrimoire.Parse.TyEnv.referredFirst`). Each expected outcome is the compiler's (the pinned nightly), as
the sweep records it in `silent-moves`, `ternary` and `destruction`.
-/

namespace MojoGrimoireTest.Elab.BorrowedValues

open MojoGrimoire.Parse MojoGrimoire.Interp

private def decls : List String :=
  ["struct T(ImplicitlyCopyable, Boolable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", copy.n)",
   "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
   "    def __deinit__(deinit self): print(\"del\", self.n)",
   "    def __bool__(self) -> Bool: return self.n > 2",
   "def ownr(var w: T, v: T): print(\"ownr\", w.n, v.n)",
   "def lend[S: Intable](x: S): print(\"lend\", Int(x))",
   "def lends[S: Intable](x: S, w: T): print(\"lends\", Int(x), w.n)",
   "def read(x: Int): print(\"read\", x)",
   "def pick(ref b: T) -> ref[b] T: return b",
   "@fieldwise_init", "struct H:", "    var a: T", "    var b: T"]

private def prints (out body : List String) : Bool :=
  match parseSubset ("\n".intercalate (decls ++ ["def main():"] ++ body.map ("    " ++ ·))) with
  | .ok p => run p 100000 == .finished out
  | .error _ => false

#guard prints ["del 4", "read 4", "lend 5", "del 5"] ["read(T(4).n)", "lend(T(5).n)"]
#guard prints ["lends 5 4", "del 5", "del 4"] ["lends(w=T(4), x=T(5).n)"]
#guard prints ["lend 5", "del 5"] ["var t = T(5)", "lend(t.n)"]
#guard prints ["move 1", "ownr 1 8", "del 1", "del 8"]
  ["var w = T(8)", "def f() {imm w}:", "    var y = T(1)", "    ownr(y, w)", "f()"]
#guard prints ["move 1", "copy 1", "del 1", "101 8", "del 101", "del 8"]
  ["var w = T(8)", "ref r = w", "var y = T(1)", "def g() {var y, imm r}:", "    print(y.n, r.n)", "g()"]
#guard prints ["copy 4", "104 4 5", "del 104", "del 5", "del 4"]
  ["var a = T(4)", "var b = T(5)", "var r = pick(a) or pick(b)", "print(r.n, a.n, b.n)"]
#guard prints ["move 1", "move 4", "del 1", "copy 4", "104 4", "del 104", "del 4"]
  ["var h = H(T(1), T(4))", "h.a = h.a or h.b", "print(h.a.n, h.b.n)"]

end MojoGrimoireTest.Elab.BorrowedValues
