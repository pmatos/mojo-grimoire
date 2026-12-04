import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer

/-!
Tests of argument exclusivity for locations passed mutably to `ref`
parameters (#381). A source that the checker accepts must also pass the
explicit recheck of its elaboration, so each accepted program here is
rechecked too. The comments give the compiler's result (nightly
1.3.0.dev2026111905); `tests/conformance/refs/exclusive_ref_*` hold the
same programs.
-/

namespace MojoGrimoireTest.Check.RefExclusivity

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

private def decls : List String := [
  "@fieldwise_init",
  "struct W(ImplicitlyCopyable):",
  "    var n: Int",
  "    def compare(ref self, other: Self):",
  "        print(self.n == other.n)",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.n)",
  "def inspect(var a: W, ref xs: List[W], w: W):",
  "    print(w.n)",
  "def share(var a: W, xs: List[W], w: W):",
  "    print(w.n)",
  "def both(ref a: W, ref b: W):",
  "    print(a.n + b.n)",
  "def two(ref a: W, b: W):",
  "    print(a.n + b.n)",
  "def fixed(w: W) -> ref [w] W:",
  "    return w"]

/-- The rejection of the source whose functions after the declarations are
the lines `ls`, or `none` when the source check accepts it and the explicit
recheck of its elaboration accepts it too. A source that the check accepts
and the recheck rejects is reported as `some ("recheck", e)`. -/
private def verdict (ls : List String) : Option (Name × CheckError) :=
  match parse ("\n".intercalate (decls ++ ls)) with
  | .error _ => some ("parse", .unknownVariable "")
  | .ok p => match SourceProgram.ofCore? p with
    | none => some ("source", .unknownVariable "")
    | some s => match checkSource s with
      | .error r => some (r.decl, r.error)
      | .ok ir => match checkElaborated ir with
        | .error r => some ("recheck", r.error)
        | .ok () => none

-- The counterexample of #512 and #514: a list passed mutably to `ref`, a
-- reference to its element passed by `read`, and a dying by-value
-- argument. The compiler reports the aliasing of `xs` and `w`.
#guard verdict ["def main():", "    var a = W(3)", "    var xs: List[W] = [W(4)]",
    "    ref w = xs[0]", "    inspect(a, xs, w)"] == some ("main", .argumentExclusivity (.var "xs"))

-- The same call with the list passed by `read`: both borrows are immutable,
-- and the compiler prints `drop 3`, `drop 3`, `4`, `drop 4`.
#guard verdict ["def main():", "    var a = W(3)", "    var xs: List[W] = [W(4)]",
    "    ref w = xs[0]", "    share(a, xs, w)"] == none

-- One variable passed to two `ref` parameters.
#guard verdict ["def main():", "    var w = W(1)", "    both(w, w)"] ==
  some ("main", .argumentExclusivity (.var "w"))

-- A `ref self` receiver and the same variable by `read`.
#guard verdict ["def main():", "    var w = W(1)", "    w.compare(w)"] ==
  some ("main", .argumentExclusivity (.var "w"))

-- A `ref` parameter forwarded to `ref` and `read`: the compiler rejects it
-- whatever the caller passes, as its mutability is a parameter.
#guard verdict ["def g(ref w: W):", "    two(w, w)", "def main():", "    var w = W(1)", "    g(w)"] ==
  some ("g", .argumentExclusivity (.var "w"))

-- A `read` parameter passed to both: two immutable borrows may overlap. The
-- compiler prints `2`, `2`, `drop 1`.
#guard verdict ["def g(w: W):", "    both(w, w)", "    two(w, w)", "def main():",
    "    var w = W(1)", "    g(w)"] == none

-- A reference returned through a `read` parameter is immutable, so it may
-- overlap a `read` argument. The compiler prints `2`, `drop 1`.
#guard verdict ["def main():", "    var w = W(1)", "    ref r = fixed(w)", "    two(r, w)"] == none

end MojoGrimoireTest.Check.RefExclusivity
