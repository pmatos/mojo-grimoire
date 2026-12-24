import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the order in which a call makes its arguments (#1753): copies,
conversions, list literals and tuples of places in the turns of the parameters,
and other tuples before those. Each expected outcome is the compiler's (the
pinned nightly), as `tests/sweep/argument-order/` records it.
-/

namespace MojoGrimoireTest.Parse.ArgumentTurns

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies and moves, and `C`
converts from `Int`. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)", "        self.n = copy.n + 100",
   "    def __init__(out self, *, deinit move: Self):", "        print(\"move\", move.n)", "        self.n = move.n",
   "struct C(ImplicitlyCopyable):", "    var n: Int",
   "    @implicit", "    def __init__(out self, n: Int):", "        print(\"conv\", n)", "        self.n = n",
   "def mk(n: Int) -> T:", "    print(\"mk\", n)", "    return T(n)",
   "def vt(var x: T, y: Tuple[T, T]):", "    print(\"vt\")",
   "def vl(var x: T, y: List[T]):", "    print(\"vl\")",
   "def vcv(var x: T, c: C, var y: T):", "    print(\"vcv\")",
   "def ovo(var x: T, var o: Optional[T]):", "    print(\"ovo\")"]

/-- What a `main` prints that makes three values, runs `body` and then reads the
values again, so that none is at its last use. -/
private def printed (body : List String) : Option (List String) :=
  let main := ["var a = T(1)", "var b = T(2)", "var c = T(3)"] ++ body ++ ["print(a.n, b.n, c.n)"]
  match parse ("\n".intercalate (pre ++ "def main():" :: main.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => match run prog 100000 with
    | .finished out => some out.dropLast
    | _ => none
  | .error _ => none

-- A copy takes its turn among the conversions.
#guard printed ["vcv(a, 5, b)"] == some ["copy 1", "conv 5", "copy 2", "vcv"]
-- A tuple of places waits for the copy before it.
#guard printed ["vt(a, (b, c))"] == some ["copy 1", "copy 2", "copy 3", "move 102", "move 103", "vt"]
-- A tuple with a call in it is made before the copy.
#guard printed ["vt(a, (b, mk(7)))"] == some ["mk 7", "copy 2", "move 102", "move 7", "copy 1", "vt"]
-- A list literal waits for the copy, but calls what stands in it first.
#guard printed ["vl(a, [b, mk(7)])"] == some ["mk 7", "copy 1", "copy 2", "move 102", "move 7", "vl"]
-- An optional value is made in its turn.
#guard (printed ["ovo(a, b)"]).map (·.take 2) == some ["copy 1", "copy 2"]

end MojoGrimoireTest.Parse.ArgumentTurns
