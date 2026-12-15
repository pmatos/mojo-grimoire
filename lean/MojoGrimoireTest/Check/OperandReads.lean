import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the order in which the operands of a failed operation are read
(#1398), where a subscript of a struct with a setter, read late, is in a
literal operand or beside one.
-/

namespace MojoGrimoireTest.Check.OperandReads

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `rc[c]` copies `c`, which is not allowed. `ri[h]` passes a function
that differs from the getter's parameter in a nested name. -/
private def header : List String :=
  ["def apply(f: def(x: Int) thin -> Int) -> Int:", "    return f(1)", "",
   "@fieldwise_init", "struct C(Movable):", "    var v: Int", "",
   "struct R(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, var c: C) -> Int:", "        return c.v",
   "    def __setitem__(mut self, var c: C, v: Int):", "        self.v = v", "",
   "struct Q(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, g: def(def(Int) thin -> Int) thin -> Int) -> Int:",
   "        return self.v",
   "    def __setitem__(mut self, g: def(def(Int) thin -> Int) thin -> Int, v: Int):",
   "        self.v = v", "",
   "struct I(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, i: Int) -> Int:", "        return i",
   "    def __setitem__(mut self, i: Int, v: Int):", "        self.v = v", "",
   "struct N(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, var c: C) -> Int:", "        return c.v", "",
   "def main():", "    var h = apply", "    var c = C(1)", "    var xs: List[Int] = [1]",
   "    var rc = R()", "    var ri = Q()", "    var rii = I()", "    var nc = N()"]

/-- The error that rejects `main`, once `stmt` ends it. -/
private def error (stmt : String) : Option CheckError :=
  match parse ("\n".intercalate (header ++ ["    " ++ stmt])) with
  | .ok prog => match run prog 100000 with
    | .rejected e => some e.error
    | _ => none
  | .error _ => none

private def copies (stmt : String) : Bool := error stmt matches some (.implicitCopy _)
private def mismatch (stmt : String) : Bool := error stmt matches some (.typeMismatch ..)
private def noInit (stmt : String) : Bool := error stmt matches some (.noMatchingInit _)
private def unknown (stmt : String) : Bool := error stmt matches some (.unknownVariable _)

-- Beside a literal, the right operand is read first.
#guard copies "print([ri[h], 2] - rc[c])"
#guard copies "print([[ri[h]], [1]] + rc[c])"
#guard copies "print([ri[h], 1] < rc[c])"
#guard mismatch "print([rc[c], 1] - ri[h])"
#guard unknown "print([ri[h], zz] - rc[c])"
#guard unknown "print([ri[h], 2] - zz)"
-- Not so beside a literal whose values misfit on their own.
#guard mismatch "print([True, ri[h]] + rc[c])"
#guard error "print([True] + rc[c])" matches some (.missingMethod ..)
-- A literal on the right is typed but not read.
#guard mismatch "print([ri[h], 1] < [rc[c], 1])"
#guard unknown "print([ri[h], 1] < [rc[c], zz])"
-- A literal that multiplies a list is read when its form shows its type.
#guard copies "print(xs * [rc[c], 1])"
#guard mismatch "print(xs * [rc[c], True])"
-- A copy inside an index comes before the value assigned.
#guard copies "rii[nc[c]] = zz"
#guard unknown "rc[c] = zz"
-- A literal index of a list: its misfit comes before the copies its match
-- makes, and after a copy that a call inside it makes.
#guard copies "print(xs[[rc[c], 1]])"
#guard error "print(xs[[rc[c], True]])" matches some (.noMatchingMethod _) | some (.typeMismatch ..)
#guard copies "print(xs[[nc[c], True]])"
-- So does the argument of an explicit list.
#guard unknown "print(List[Int]([ri[h], zz]))"
#guard copies "print(List[Int]([nc[c], zz]))"
#guard error "print(List[Int](ri[h]))" matches some (.noMatchingInit _)
#guard mismatch "print(List[Int]([ri[h], 1]))"
-- A literal inside another is built first, so its copies come first.
#guard copies "print(List[Int]([1, [rc[c]]]))"
-- Not so when the first element is a literal, or beside another argument:
-- nothing can match, so no subscript is read late.
#guard noInit "print(List[Int]([[1], rc[c]]))"
#guard noInit "print(List[Int](rc[c], 1))"
#guard noInit "print(List[Int](1, [ri[h], 2]))"
#guard copies "print(List[Int](ri[h], nc[c]))"
#guard unknown "print(List[Int](ri[h], zz))"
#guard error "xs.__init__(ri[h], 1)" matches some (.noMatchingMethod _)

end MojoGrimoireTest.Check.OperandReads
