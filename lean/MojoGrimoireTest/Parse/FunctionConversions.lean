import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of which functions with `*xs` or `**k` convert to which types, and which a bound takes (#1917).
Each verdict and each printed line is the pinned compiler's (`tests/sweep/variadics`, `fc_*`, and `tests/sweep/function-references`, `rc_*`).
-/

namespace MojoGrimoireTest.Parse.FunctionConversions

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def decls : List String :=
  ["struct Z(Copyable):", "    var n: Int",
   "    @implicit", "    def __init__(out self, n: Int):", "        self.n = n",
   "def many(x: Int, *a: Int) -> Int:", "    return x + len(a)",
   "def changed(mut *a: Int) -> Int:", "    return len(a)",
   "def keys(x: Z, var **k: Int) -> Int:", "    return len(k)",
   "def nested(*a: def(*Int) thin -> Int) -> Int:", "    return len(a)",
   "def one(g: def(*Int) thin -> Int) -> Int:", "    return 1",
   "def listed(g: List[def(*Int) thin -> Int]) -> Int:", "    return 1",
   "def place(z: Z, y: Z) -> ref[z.n] Int:", "    return z.n",
   "def plain(x: Int) -> Int:", "    return x",
   "def takes(g: def(x: Int, *a: Int) raises thin -> Int) raises:", "    print(g(1, 2))",
   "def takes(g: Int):", "    print(g)",
   "def many_bound[F: def(x: Int, *a: Int) -> Int](g: F):", "    print(g(1, 2))",
   "def raises_bound[F: def(x: Int, *a: Int) raises -> Int](g: F) raises:", "    print(g(1, 2))",
   "def mut_bound[F: def(x: Int, mut *a: Int) -> Int](g: F):", "    pass",
   "def plain_bound[F: def(x: Int) -> Int](g: F):", "    print(g(1))",
   "def through[F: def(x: Int) -> Int](g: F):", "    plain_bound(g)",
   "def held(g: def(x: Int) thin -> Int):", "    print(g(3))",
   "def main() raises:"]

private def read (body : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (decls ++ body.map ("    " ++ ·)))

private def prints (body : List String) (out : List String) : Bool :=
  (read body).toOption.map (run · 100000) == some (.finished out)

private def rejects (body : List String) (e : CheckError → Bool) : Bool :=
  match read body with
  | .error (.rejected r) => e r.error
  | .error _ => false
  | .ok p => match run p 100000 with
    | .rejected r => e r.error
    | _ => false

private def mismatch : CheckError → Bool := (· matches .typeMismatch ..)

-- Names of `*xs` and of parameters that take an argument by position do not matter.
#guard prints ["var g = many", "var h: def(y: Int, *b: Int) thin -> Int = g", "print(h(1, 2, 3))"] ["3"]
-- With `*xs`, a further conversion is chosen and fails, also among several functions.
#guard rejects ["var h: def(x: Int, *a: Int) raises thin -> Int = many"] mismatch
#guard rejects ["takes(many)"] mismatch
#guard rejects ["var g = many", "takes(g)"] mismatch
#guard rejects ["var h: def(mut *a: Int) raises thin -> Int = changed"] (· matches .immutablePlace _)
#guard rejects ["var h: def(*a: Int) thin -> Int = changed"] mismatch
-- With `**k` alone, the name converts and a variable does not.
#guard prints ["var h: def(mut x: Z, var **j: Int) raises thin -> Int = keys", "var z = Z(1)", "print(h(z, a=1, b=2))"] ["2"]
#guard rejects ["var g = keys", "var h: def(x: Z, var **j: Int) thin -> Int = g"] mismatch
#guard prints ["var g = keys", "g = keys", "print(g(Z(1), a=1))"] ["1"]
-- A type that names one with `*xs` is not the same as its own text elsewhere.
#guard rejects ["var h: def(*a: def(*Int) thin -> Int) thin -> Int = nested"] mismatch
#guard prints ["var h: def(g: def(*Int) thin -> Int) thin -> Int = one", "print(1)"] ["1"]
#guard rejects ["var g = one", "var h: def(g: def(*Int) thin -> Int) thin -> Int = g"] mismatch
#guard rejects ["var h: def(g: List[def(*Int) thin -> Int]) thin -> Int = listed"] mismatch
-- Only the parameters that a reference points into must be passed in the same way, and `raises` is not added.
#guard prints ["var h: def(a: Z, mut b: Z) thin -> ref[a, b] Int = place", "var z = Z(1)", "var y = Z(2)", "print(h(z, y))"] ["1"]
#guard rejects ["var h: def(mut a: Z, b: Z) thin -> ref[a.n] Int = place"] mismatch
#guard rejects ["var h: def(a: Z, b: Z) raises thin -> ref[a.n] Int = place"] mismatch
#guard prints ["var h: def(mut a: Z, b: Z) raises thin -> Int = place", "var z = Z(1)", "print(h(z, Z(2)))"] ["1"]
-- A bound takes a name, a constant and a value of such a type, and no function that a variable holds.
#guard prints ["many_bound(many)", "plain_bound(plain)", "through(plain)", "comptime g = plain", "plain_bound(g)"] ["2", "1", "1", "1"]
#guard rejects ["var g = many", "many_bound(g)"] mismatch
#guard rejects ["var g = plain", "plain_bound(g)"] mismatch
#guard rejects ["var g: def(x: Int) thin -> Int = plain", "var h = g", "plain_bound(h)"] mismatch
#guard rejects ["raises_bound(many)"] mismatch
#guard rejects ["mut_bound(many)"] mismatch
#guard prints ["var g = plain", "held(g)"] ["3"]

end MojoGrimoireTest.Parse.FunctionConversions
