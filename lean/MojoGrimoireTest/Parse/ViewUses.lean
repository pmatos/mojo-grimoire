import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what a view can be given to and made of (#1225): a conditional
expression, `in`, `sort`, `reversed`, and views of literals. Each verdict is
the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.ViewUses

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def counted : List String :=
  ["def n(k: Int) -> Int:", "    print(\"n\", k)", "    return k"]

private def shown : List String := ["def show(a: Span[Int, _]):", "    print(a)"]

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body : List String) : Option Outcome :=
  let source := "\n".intercalate (counted ++ shown ++
    ["def main():", "    var xs: List[Int] = [1, 2, 3]"] ++ body.map ("    " ++ ·)) ++ "\n"
  match parseSubset source with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) : Bool := outcome body == some (.finished out)

/-- Whether the program is rejected in `main` with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) : Bool :=
  match outcome body with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

-- `unsafe_get` names an element, by an index of any integer type.
#guard prints ["var a = xs[:]", "a.unsafe_get(UInt8(1)) = 9", "ref r = a.unsafe_get(0)", "r += 1",
    "print(a.unsafe_get(n(2)), xs)"]
  ["n 2", "3 [2, 9, 3]"]
#guard rejects ["print(xs[:].unsafe_get(0.5))"] (· matches .violatedConstraint ..)

-- A conditional whose arms are slices evaluates the bounds of the arm that it
-- chooses, and shows either list.
#guard prints ["var ys = [4, 5, 6]", "var c = len(xs) == 3", "var a = xs[1:] if c else ys[:n(1)]",
    "a[0] = 9", "print(a)", "print(xs)"]
  ["[9, 3]", "[1, 9, 3]"]
#guard prints ["var ys = [4, 5, 6]", "var c = len(xs) == 2", "var a = xs[n(1):] if c else ys[:n(2)]",
    "print(a)"]
  ["n 2", "[4, 5]"]
#guard prints ["var c = len(xs) == 2", "print(xs if c else xs[2:])", "print(xs[:1] if c else xs)"]
  ["[3]", "[1, 2, 3]"]
#guard rejects ["var ys = [4, 5, 6]", "var c = len(xs) == 2", "var a = xs[1:] if c else ys[1:]",
    "xs.append(1)", "print(a)"] (· matches .invalidatedReference ..)
#guard outcome ["var c = len(xs) == 3", "print(xs[1:] if c else xs[7:])",
    "print(xs[1:] if not c else xs[7:])"] == some (.failed .indexOutOfBounds ["[2, 3]"])
-- So does one whose arms are variables of a view.
#guard prints ["var a = xs[1:]", "var b = xs[:1]", "var c = len(xs) == 2", "var d = a if c else b",
    "a = xs[:]", "print(d)", "print(b if c else a)"]
  ["[1]", "[1, 2, 3]"]
#guard prints ["var ys = [4, 5, 6]", "var a = ys[1:]", "var c = len(xs) == 2", "print(xs[1:] if c else a)"]
  ["[5, 6]"]
#guard prints ["var a = xs[1:]", "var b = xs[:1]", "var c = len(xs) == 3", "var d = xs[:]",
    "d = a if c else b", "a = b", "print(d)"]
  ["[2, 3]"]
-- A store goes into the list that the condition chooses.
#guard prints ["var ys: List[Int] = [4, 5, 6]", "var c = len(xs) == 3",
    "(xs[1:] if c else ys[1:])[0] = 8", "(xs if not c else ys)[1:][0] = 9", "print(xs)", "print(ys)"]
  ["[1, 8, 3]", "[4, 9, 6]"]
-- A list is an arm beside a view of the same list only.
#guard rejects ["var ys: List[Int] = [4, 5, 6]", "print(xs if len(xs) == 3 else ys[1:])"]
  (· matches .typeMismatch ..)
-- A list that a conditional chooses is passed as a view. Its literals are arrays,
-- which need one length.
#guard prints ["var ys: List[Int] = [4, 5, 6]", "var c = len(xs) == 2", "show(xs if c else ys)"]
  ["[4, 5, 6]"]
#guard rejects ["var c = len(xs) == 2", "show([1] if c else [2, 3])"] (· matches .typeMismatch ..)
-- Membership compares elements, and a value of another type fits none.
#guard prints ["var a = xs[1:]", "print(1 in a, 3 in a, 1 not in a)", "print(2 in xs[:1])"]
  ["False True True", "False"]
#guard rejects ["print(\"a\" in xs[1:])"] (· matches .noMatchingMethod ..)
-- `sort` sorts the elements that a view shows, in place.
#guard prints ["var ys = [5, 3, 9, 1]", "sort(ys[1:])", "print(ys)", "sort(Span(ys))", "print(ys)"]
  ["[5, 1, 3, 9]", "[1, 3, 5, 9]"]
-- `reversed` of a view runs from its last element, and changes it by `ref`.
#guard prints ["for x in reversed(xs[1:]):", "    print(x)"]
  ["3", "2"]
#guard prints ["var a = xs[:2]", "for ref x in reversed(a):", "    x += 1", "print(xs)"]
  ["[2, 3, 3]"]
-- A literal is held by a list, or an array, of its own.
#guard prints ["print([4, 5, 6][1:])", "var a = [4, 5, 6][:2]", "print(a)"]
  ["[5, 6]", "[4, 5]"]
#guard prints ["var a = Span([1, 2])", "print(a[1], len(a))"]
  ["2 2"]

end MojoGrimoireTest.Parse.ViewUses
