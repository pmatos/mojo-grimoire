import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of functions with a `ref` parameter as values (#934): no values of a program that
runs, but constants, arguments in brackets, and arguments that a function type bounds.
Each verdict and each printed line is the pinned compiler's (`tests/sweep/function-references`).
-/

namespace MojoGrimoireTest.Parse.ReferenceParameters

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def decls : List String :=
  ["struct S(Copyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def me(ref self) -> Int:", "        return self.n",
   "    def mm(mut self) -> Int:", "        self.n += 1", "        return self.n",
   "def f(ref s: S) -> Int:", "    return s.n",
   "def fread(s: S) -> Int:", "    return s.n + 10",
   "def fmut(mut s: S) -> Int:", "    s.n += 1", "    return s.n + 20",
   "def bound[F: def(ref s: S) -> Int](h: F):", "    var s = S(3)", "    print(h(s))",
   "def changes[F: def(mut s: S) -> Int](h: F):", "    var s = S(3)", "    print(h(s))",
   "def inside[h: def(ref s: S) thin -> Int]():", "    var s = S(3)", "    print(h(s))",
   "def whole[T: AnyType](h: T):", "    print(1)",
   "def main():", "    var s = S(5)"]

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

private def arity : CheckError → Bool := (· matches .arityMismatch ..)

private def mismatch : CheckError → Bool := (· matches .typeMismatch ..)

-- No value of a program that runs.
#guard rejects ["var h = f"] arity
#guard rejects ["var h = [f]"] arity
#guard rejects ["whole(f)"] arity
#guard rejects ["var h: def(ref s: S) thin -> Int = f"] arity
#guard rejects ["var h: def(mut s: S) thin -> Int = f"] mismatch
#guard prints ["_ = f", "var xs: List[def(ref s: S) thin -> Int] = []", "print(len(xs))"] ["0"]
-- A constant, also of a written type, and a method.
#guard prints ["comptime h = f", "print(h(s))"] ["5"]
#guard prints ["comptime h: def(ref s: S) thin -> Int = f", "print(h(s))"] ["5"]
#guard prints ["comptime h = S.me", "print(h(s))"] ["5"]
#guard prints ["comptime h = S.mm", "print(h(s), s.n)"] ["6 6"]
-- The struct has the method once, also beside a call by its name.
#guard prints ["comptime h = S.me", "print(h(s), S.me(s), s.me())"] ["5 5 5"]
-- A bound with `ref` takes `ref` and read parameters, one with `mut` no `ref` one.
#guard prints ["bound(f)", "bound(fread)", "bound(S.me)"] ["3", "13", "3"]
#guard rejects ["bound(fmut)"] mismatch
#guard prints ["changes(fread)", "changes(fmut)", "changes(S.mm)"] ["13", "24", "4"]
#guard rejects ["changes(f)"] mismatch
#guard rejects ["changes(S.me)"] mismatch
-- The same for a type in brackets.
#guard prints ["inside[f]()", "inside[fread]()", "inside[S.me]()"] ["3", "13", "3"]
#guard rejects ["inside[fmut]()"] mismatch

end MojoGrimoireTest.Parse.ReferenceParameters
