import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `p.copy(…)` called with arguments (#410). The parser reads
`p.copy()` as a copy, and a call with arguments as one of the method
`copy`, which takes none: the compiler types the arguments, then reports
`arityMismatch`, on a list or an array whatever its elements, an `Int`, a
`Bool` and a struct that can be copied. A struct that cannot be copied
has no `copy`, `notCopyable`, before its arguments are typed. Each verdict
is the pinned compiler's for the program, probed on the nightly
1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.CopyArgs

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct `C` that can be copied, a struct `M` that cannot, each with
the field `x`, then `main`, whose body is `body`. -/
private def program (body : List String) : List String :=
  ["@fieldwise_init", "struct C(Copyable):", "    var x: Int",
   "@fieldwise_init", "struct M(Movable):", "    var x: Int",
   "def main():"] ++ body.map ("    " ++ ·)

private def rejects (body : List String) (e : CheckError) : Bool :=
  runLines (program body) == some (.rejected ⟨"main", e⟩)

private def prints (body out : List String) : Bool :=
  runLines (program body) == some (.finished out)

private def arity : CheckError := .arityMismatch "copy" 0 1

-- Each type that can be copied has `copy`, which takes no argument.
#guard rejects ["var xs: List[Int] = [1]", "var ys = xs.copy(1)"] arity
#guard rejects ["var xs: List[Int] = [1]", "var ys = xs.copy(1, 2)"]
  (.arityMismatch "copy" 0 2)
#guard rejects ["var xs = [1, 2]", "var ys = xs.copy(xs)"] arity
#guard rejects ["var x = 1", "print(x.copy(1))"] arity
#guard rejects ["var b = True", "print(not b.copy(1))"] arity
#guard rejects ["var c = C(1)", "var d = c.copy(1)"] arity
-- A list or an array of values that cannot be copied has it too.
#guard rejects ["var xs: List[M] = []", "var ys = xs.copy(1)"] arity
#guard rejects ["var xs = [M(1), M(2)]", "var ys = xs.copy(1)"] arity
-- A struct that cannot be copied has none, before its arguments.
#guard rejects ["var m = M(1)", "var n = m.copy(1)"] (.notCopyable (.struct "M"))
#guard rejects ["var m = M(1)", "var n = m.copy(zz)"] (.notCopyable (.struct "M"))
-- The arguments are typed first; reading them, and the receiver, comes
-- after.
#guard rejects ["var xs: List[Int] = [1]", "var ys = xs.copy(zz)"] (.unknownVariable "zz")
#guard rejects ["var c = C(1)", "var d = c.copy(zz)"] (.unknownVariable "zz")
#guard rejects ["var xs: List[Int] = [1]", "var k: Int", "var ys = xs.copy(k)"] arity
#guard rejects ["var xs: List[Int]", "var ys = xs.copy(1)"] arity
#guard rejects ["var xs: List[Int] = [1]", "var zs = xs^", "var ys = xs.copy(1)"] arity
-- In an operand, an argument, or a nested call.
#guard rejects ["var xs: List[Int] = [1]", "print(xs.copy(1) == xs)"] arity
#guard rejects ["var xs: List[Int] = [1]", "print(len(xs.copy(1)))"] arity
#guard rejects ["var xs: List[Int] = [1]", "xs.append(xs.copy(1))"] arity
#guard rejects ["var xs: List[Int] = [1]", "var ys = xs.copy(xs.copy(1))"] arity
-- Bound with `ref`, the call is checked first, as the compiler does; so is
-- any method called with another number of arguments than it takes.
#guard rejects ["var xs: List[Int] = [1]", "ref r = xs.copy(1)"] arity
#guard rejects ["var xs: List[Int] = [1]", "ref r = xs.copy(zz)"] (.unknownVariable "zz")
#guard rejects ["var xs: List[Int] = [1]", "ref r = xs.pop(1, 2)"] (.noMatchingMethod "pop")
#guard runLines (["def f(xs: List[Int]) -> ref [xs] List[Int]:", "    return xs.copy(1)",
    "def main():", "    var xs: List[Int] = [1]", "    print(len(f(xs)))"]) ==
  some (.rejected ⟨"f", arity⟩)
-- `copy()` itself, and a struct's own `copy`, are unchanged.
#guard prints ["var xs: List[Int] = [1]", "var ys = xs.copy()", "print(len(ys))"] ["1"]
#guard prints ["var c = C(4)", "var d = c.copy()", "print(d.x)"] ["4"]
#guard runLines (["@fieldwise_init", "struct S(Copyable):", "    var x: Int",
    "    def copy(self, k: Int) -> Int:", "        return self.x + k",
    "def main():", "    var s = S(1)", "    print(s.copy(1))"]) == some (.finished ["2"])
-- A field named `copy` keeps #196's `missingMethod` of `__call__`.
#guard runLines (["@fieldwise_init", "struct S(Movable):", "    var copy: Int",
    "def main():", "    var s = S(1)", "    var t = s.copy(1)"]) ==
  some (.rejected ⟨"main", .missingMethod .int "__call__"⟩)

end MojoGrimoireTest.Parse.CopyArgs
