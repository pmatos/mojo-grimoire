import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `q[i] = v` whose index differs from the getter's parameter only in
the names of nested function types (#1398): that mismatch waits until the
setter's call, after the value, but a mismatch inside a call in the index
is reported when the index is typed, before the value.
-/

namespace MojoGrimoireTest.Check.SetterIndexRename

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `FN` names a function that takes a function. `apply`'s type differs
from `FN` only in the name of its nested parameter. -/
private def header : List String :=
  ["def apply(f: def(x: Int) thin -> Int) -> Int:", "    return f(1)", "",
   "def pick(g: def(def(Int) thin -> Int) thin -> Int)" ++
     " -> def(def(Int) thin -> Int) thin -> Int:",
   "    return g", "",
   "struct Q(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, g: def(def(Int) thin -> Int) thin -> Int) -> Int:",
   "        return self.v",
   "    def __setitem__(mut self, g: def(def(Int) thin -> Int) thin -> Int, v: Int):",
   "        self.v = v", "",
   "def t(g: def(def(Int) thin -> Int) thin -> Int):",
   "    var h = apply", "    var q = Q()"]

/-- The class of the error that rejects `t`, once `stmt` ends it. -/
private def outcome (stmt : String) : Option Outcome :=
  match parse ("\n".intercalate (header ++ ["    " ++ stmt, "", "def main():", "    print(1)"])) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def mismatch (stmt : String) : Bool :=
  outcome stmt matches some (.rejected ⟨"t", .typeMismatch _ _⟩)

-- Inside a call in the index, the mismatch comes before the value's errors.
#guard mismatch "q[pick(h)] = zz"
#guard mismatch "q[pick(h)] = q.nope"
-- With the index's own names matching, the value's error comes first.
#guard outcome "q[pick(g)] = zz" matches some (.rejected ⟨"t", .unknownVariable _⟩)
-- The index itself renamed: the value's error still comes first.
#guard outcome "q[h] = zz" matches some (.rejected ⟨"t", .unknownVariable _⟩)
#guard outcome "q[pick(g)] = 2" matches some (.finished _)

end MojoGrimoireTest.Check.SetterIndexRename
