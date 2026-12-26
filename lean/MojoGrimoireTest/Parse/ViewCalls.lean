import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the methods of a view that other operations give, of loops that only read a view, and
of conditional expressions with several views (#1225). Each verdict is the
pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.ViewCalls

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body before : List String) (raises : Bool) : Option Outcome :=
  let main := if raises then "def main() raises:" else "def main():"
  match parseSubset ("\n".intercalate (before ++
    [main, "    var xs: List[Int] = [2, 4, 6, 8]", "    var s = Span(xs)"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) (raises := false) : Bool :=
  outcome body before raises == some (.finished out)

/-- Whether `main` is rejected with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := []) : Bool :=
  match outcome body before false with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

-- `as_imm` is the same view, which only reads.
#guard prints ["var i = s.as_imm()", "xs[0] = 3", "print(xs[1:].as_imm())"] ["[4, 6, 8]"]
#guard rejects ["var i = s.as_imm()", "i[0] = 1"] (· matches .immutablePlace ..)
#guard rejects ["var i = s.as_imm()", "s = i"] (· matches .typeMismatch ..)

-- `unsafe_subspan` takes its arguments by name, in any order.
#guard prints ["var t = s.unsafe_subspan(length=2, offset=1)", "t[0] = 5", "print(t)", "print(xs)"] ["[5, 6]", "[2, 5, 6, 8]"]
#guard rejects ["print(s.unsafe_subspan(1, 2))"] (· matches .arityMismatch ..)

#guard prints ["s.unsafe_swap_elements(0, 3)", "print(xs)"] ["[8, 4, 6, 2]"]

-- The search asks about a fixed sequence of elements.
#guard prints ["print(s.binary_search_by(cmp))", "print(s[4:].binary_search_by(cmp))"] ["c 4", "c 6", "c 6", "2", "None"]
  ["def cmp(x: Int) -> Int:", "    print(\"c\", x)", "    return x - 6"]
-- A closure that changes a variable, and a variable that holds a function.
#guard prints ["var n = 0", "def cmp(x: Int) {mut n} -> Int:", "    n += 1", "    return x - 5",
  "print(s.binary_search_by(cmp))", "print(n)"] ["None", "3"]
#guard rejects ["var f = cmp", "print(s.binary_search_by(f))"] (· matches .typeMismatch ..)
  ["def cmp(x: Int) -> Int:", "    return x - 6"]

-- Iterators by name, and members without their call.
#guard prints ["var r = s.__reversed__()", "print(next(r), next(r))"] ["8 6"] (raises := true)
#guard rejects ["var f = s.fill"] (· matches .unsupportedBoundMethod ..)
#guard rejects ["_ = s.append"] (· matches .unknownAttribute ..)
#guard rejects ["s.mut = True"] (· matches .immutablePlace ..)
#guard prints ["print(s.__unsafe_is_trivially_copyable)"] ["True"]

-- A plain loop over a view only reads.
#guard rejects ["for x in s:", "    x += 1"] (· matches .immutablePlace ..)
#guard rejects ["for x in reversed(xs[1:]):", "    x += 1"] (· matches .immutablePlace ..)
#guard prints ["for ref x in reversed(s):", "    x += 1", "print(xs)"] ["[3, 5, 7, 9]"]
-- The loop over a view that no place holds is no call that is given the view.
#guard prints ["var l: List[List[Int]] = [[1], [2]]", "ref v = l[0][0]", "for x in Span(l):", "    pass", "print(v)"] ["1"]

-- Conditional expressions with several views.
#guard prints ["var ys: List[Int] = [1, 3]", "var b = len(xs) > 5",
  "var q = xs[1:] if b else (ys[:1] if len(xs) > 2 else xs[2:])", "q[0] = 7", "print(q)", "print(xs, ys)"]
  ["[7]", "[2, 4, 6, 8] [7, 3]"]
#guard prints ["var b = len(xs) > 5", "print(xs[1:] if b else (xs if b else xs[2:]))"] ["[6, 8]"]
#guard rejects ["var ys: List[Int] = [1, 3]", "var b = len(xs) > 5", "var q = xs[1:] if b else (xs if b else ys)"]
  (· matches .typeMismatch ..)
#guard rejects ["var q = s.as_imm() if len(xs) > 5 else s", "q[0] = 1"] (· matches .immutablePlace ..)

end MojoGrimoireTest.Parse.ViewCalls
