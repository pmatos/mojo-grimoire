import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of views and lists that meet in one expression (#1225), and of
`deinit_with` (#1891): parts of a transferred place, views on a line of
their own, literals for `ref` parameters, overloads by the kind of a view,
operands of both types, `repr`, and closures as consumers. Each verdict is
the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.ViewsBesideLists

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program `before` with the body of `main`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def outcome (body before : List String) : Option Outcome :=
  let source := "\n".intercalate (before ++
    ["def main() raises:", "    var xs: List[Int] = [1, 2, 3]"] ++ body.map ("    " ++ ·)) ++ "\n"
  match parseSubset source with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome body before == some (.finished out)

/-- Whether the program is rejected with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := []) : Bool :=
  match outcome body before with
  | some (.rejected r) => e r.error
  | _ => false

-- A part read from a transfer in parentheses borrows the place, which stays initialized.
#guard prints ["print((xs^)[0], len((xs^)[1:]))", "xs.append(4)", "print(xs)"] ["1 2", "[1, 2, 3, 4]"]
#guard prints ["var a = (xs^)[1:]", "print(a)"] ["[2, 3]"]
-- The view that it gives only reads.
#guard rejects ["var a = (xs^)[0:]", "a[0] = 7", "print(a)"] (· matches .immutablePlace ..)
-- Parentheses are needed.
#guard outcome ["var a = xs^[0:]", "print(a)"] [] == none

-- A view on a line of its own is made, with its bounds checked, and dropped.
#guard prints ["xs[1:]", "print(xs)"] ["[1, 2, 3]"]

-- A literal whose elements convert, and one with an element that does not, for a `ref` view.
#guard rejects ["f([1.5, 2])"] (· matches .noMatchingInit ..) ["def f(ref s: Span[Float64, _]):", "    print(s)"]
#guard rejects ["f([\"a\"])"] (· matches .typeMismatch ..) ["def f(ref s: Span[Int, _]):", "    print(s)"]

-- A reference to a `ref` parameter may not be given another view.
#guard rejects ["var v = xs[:]", "f(v)"] (· matches .immutablePlace ..)
  ["def f(ref s: Span[Int, _]):", "    ref r = s", "    r = s[1:]"]

-- Which overload a view runs, by whether it may change its elements.
private def kinds : List String :=
  ["def f(s: MutSpan[Int, _]) -> Int:", "    return 1", "def f(s: ImmSpan[Int, _]) -> Int:", "    return 2",
    "def g(ys: List[Int]) -> Int:", "    return f(ys[0:1])"]
#guard prints ["print(f(xs[0:1]), g(xs))"] ["1 2"] kinds

-- `swap_elements` raises for an index greater than the length.
#guard prints ["try:", "    xs[0:2].swap_elements(0, 3)", "except e:", "    print(\"raised\")", "print(xs)"]
  ["raised", "[1, 2, 3]"]

-- A list beside a view: equality takes the two, and no other operator does.
#guard prints ["print(xs[:] == xs.copy(), xs.copy() == xs[0:2])"] ["True False"]
#guard rejects ["print(xs + xs[:])"] (· matches .typeMismatch ..)
#guard rejects ["print(xs[:] + xs)"] (· matches .missingMethod ..)

-- A conditional of a view and another list has no type, also in a loop.
#guard rejects ["var ys: List[Int] = [3]", "for t in (xs[1:] if len(xs) == 1 else ys):", "    print(t)"]
  (· matches .typeMismatch ..)

-- A slice after the name of a function gives it a parameter.
#guard rejects ["print(num[0:1])"] (· matches .arityMismatch ..) ["def num(n: Int) -> Int:", "    return n"]

-- `repr` tells whether the view may change its elements, which a `Span[T, _]` parameter leaves open.
#guard prints ["print(repr(xs[0:1]))", "f(xs)"]
  ["Span[mut=True, SIMD[DType.int, 1]]([Int(1)])", "Span[mut=False, SIMD[DType.int, 1]]([Int(1)])"]
  ["def f(xs: List[Int]):", "    print(repr(xs[0:1]))"]
#guard outcome ["f(xs)"] ["def f(s: Span[Int, _]):", "    print(repr(s))"] == none

-- `deinit_with` of a closure, whose changes of a variable that it captures `mut` stay.
#guard prints ["var k = 0", "def eat(var x: Int) {mut k}:", "    k += x", "xs^.deinit_with(eat)", "print(k)"] ["6"]
-- A function that gives a value does not fit.
#guard rejects ["xs^.deinit_with(eat)"] (· matches .typeMismatch ..) ["def eat(var x: Int) -> Int:", "    return x"]
-- Neither does a variable that holds a plain function.
#guard rejects ["var f = eat", "xs^.deinit_with(f)"] (· matches .typeMismatch ..) ["def eat(var x: Int):", "    print(x)"]

end MojoGrimoireTest.Parse.ViewsBesideLists
