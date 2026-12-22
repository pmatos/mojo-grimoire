import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a receiver that moves into a `var self` at its last use, of values
copied from the reference that a call returns, and of the temporaries of a
method that raises (#1593, #1594). Each expected outcome is the compiler's
(the pinned nightly), as `tests/sweep/transfers/lr_*`,
`tests/sweep/transfers/cr_*` and `tests/sweep/raising/g_method_temp` record it.
-/

namespace MojoGrimoireTest.Elab.LastReceiver

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies and its death, and
`B.get` returns a reference to a part of its receiver. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "    def f(var self, k: Int) -> Int:", "        print(\"f\", self.n)", "        return k",
   "    def h(var self, var d: T):", "        print(\"h\", self.n, d.n)",
   "    def r(self, d: T) raises:", "        raise Error(\"no\")",
   "struct B(Movable):", "    var a: T", "    var b: T",
   "    def __init__(out self, n: Int):", "        self.a = T(n)", "        self.b = T(n + 1)",
   "    def get(ref self) -> ref[self] T:", "        print(\"get\")", "        return self.a",
   "def two(var a: T, var b: T):", "    print(\"two\")",
   "def main():"]

/-- Parses and runs the program of `pre` whose `main` is `body`; a syntax
error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

-- A variable gives its value to `self` at its last use.
#guard runMain ["var x = T(1)", "print(x.f(3))"] == some (.finished ["f 1", "del 1", "3"])
#guard runMain ["var x = T(1)", "print(x.f(3) + x.f(4))"] ==
  some (.finished ["copy 1", "f 101", "del 101", "f 1", "del 1", "7"])

-- An argument that is a value by then leaves it free to move.
#guard runMain ["var x = T(1)", "print(x.f(x.n + 1))"] == some (.finished ["f 1", "del 1", "2"])

-- It is copied when an argument reads it later, or takes its value.
#guard runMain ["var x = T(1)", "print(x.f(x.n))"] ==
  some (.finished ["copy 1", "del 1", "f 101", "del 101", "1"])
#guard runMain ["var x = T(1)", "x.h(x)"] ==
  some (.finished ["copy 1", "h 101 1", "del 1", "del 101"])

-- A field is always copied.
#guard runMain ["var b = B(1)", "print(b.a.f(3))"] ==
  some (.finished ["copy 1", "del 1", "del 2", "f 101", "del 101", "3"])

-- What a returned reference points into dies right after the copy.
#guard runMain ["var x = B(1)", "var y = B(3)", "two(x.get(), y.a)"] ==
  some (.finished
    ["get", "copy 1", "del 1", "del 2", "copy 3", "del 3", "del 4", "del 103", "del 101", "two"])

-- The old value of an element dies between the call and the copy.
#guard runMain ["var x = B(1)", "var xs: List[T] = [T(7)]", "xs[0] = x.get()", "print(xs[0].n)"] ==
  some (.finished ["get", "del 7", "copy 1", "del 1", "del 2", "101", "del 101"])

-- A method that raises destroys the temporaries it was given.
#guard runMain ["var x = T(1)", "try:", "    x.r(T(4))", "except e:", "    print(\"caught\")"] ==
  some (.finished ["del 4", "del 1", "caught"])

end MojoGrimoireTest.Elab.LastReceiver
