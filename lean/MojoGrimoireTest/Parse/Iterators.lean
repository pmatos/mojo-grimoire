import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the functions of the prelude that make an iterator of others
(#1825), and of the moves of a tuple that `var a, b = e` takes apart (#1332).
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/iterators/` and `tests/sweep/tuples/` record it.
-/

namespace MojoGrimoireTest.Parse.Iterators

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- A struct that prints each of its copies, moves and deaths. -/
private def moving : List String :=
  ["struct M(Copyable, Movable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100",
   "        print(\"copy\", copy.n)",
   "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n",
   "        print(\"move\", move.n)",
   "    def __del__(deinit self):", "        print(\"del\", self.n)",
   "def two() -> Tuple[M, M]:", "    return (M(1), M(2))",
   "def odd(n: Int) -> Bool:", "    return n % 2 == 1",
   "def half(n: Int) -> Float64:", "    return Float64(n) / 2"]

/-- What a `main` of the lines `body` does, after the declarations `moving`;
`none` when it is not read. -/
private def runMain (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (moving ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 1000000)
  | .error _ => none

/-- What a `main` of the lines `body` prints from the line `--` on. -/
private def printed (body : List String) : Option (List String) :=
  match runMain body with
  | some (.finished ls) => some ((ls.dropWhile (· != "--")).drop 1)
  | _ => none

/-- The error that rejects a `main` of the lines `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match runMain body with
  | some (.rejected r) => some r.error
  | _ => none

/-- A list `xs` of numbers. -/
private def numbers : List String := ["var xs: List[Int] = [5, 6, 7]", "print(\"--\")"]

/-- Two lists `a` and `b` of one `M` each. -/
private def lists : List String :=
  ["var a = List[M]()", "a.append(M(1))", "var b = List[M]()", "b.append(M(2))", "print(\"--\")"]

-- The elements.
#guard printed (numbers ++ ["for i, x in enumerate(xs, start=2): print(i, x)"]) == some ["2 5", "3 6", "4 7"]
#guard printed (numbers ++ ["for a, b in zip(xs, range(2)): print(a, b)"]) == some ["5 0", "6 1"]
#guard printed (numbers ++ ["for x in map(xs, half): print(x)"]) == some ["2.5", "3.0", "3.5"]
#guard printed (numbers ++ ["for x in filter(xs, odd): print(x)"]) == some ["5", "7"]
#guard printed (numbers ++ ["for i, x in enumerate(filter(xs, odd)): print(i, x)"]) == some ["0 5", "1 7"]
#guard printed (numbers ++ ["for x in reversed(xs): print(x)"]) == some ["7", "6", "5"]
#guard printed (numbers ++ ["for ref x in reversed(xs): x += 1", "print(xs)"]) == some ["[6, 7, 8]"]

-- `reversed` of ranges, from the last element that the range has.
#guard printed ["print(\"--\")", "for x in reversed(range(1, 10, 3)): print(x)"] == some ["7", "4", "1"]
#guard printed ["print(\"--\")", "for x in reversed(range(10, 1, -4)): print(x)"] == some ["2", "6", "10"]
#guard printed ["print(\"--\")", "for x in reversed(range(3, 1)): print(x)"] == some []
#guard printed ["print(\"--\")", "for i, x in enumerate(reversed(range(2))): print(i, x)"] == some ["0 1", "1 0"]

-- What a step costs, over a borrowed and an owned list.
#guard printed (lists ++ ["for i, x in enumerate(a): print(x.n)"]) ==
  some ["copy 1", "move 101", "move 101", "101", "del 101", "del 1"]
#guard printed (lists ++ ["for i, x in enumerate(a^): print(x.n)"]) ==
  some ["move 1", "move 1", "move 1", "1", "del 1"]
-- A name that nothing uses costs one move more.
#guard printed (lists ++ ["for p in enumerate(a^): print(p[0])"]) ==
  some ["move 1", "move 1", "move 1", "0", "del 1"]
#guard printed (lists ++ ["for p in enumerate(a^): print(0)"]) ==
  some ["move 1", "move 1", "move 1", "move 1", "del 1", "0"]
#guard printed (lists ++ ["for p in a^: print(0)"]) == some ["move 1", "move 1", "del 1", "0"]

-- So does one that only a nested block, or an operand that may not run, reads.
#guard printed ("var t = True" :: lists ++ ["for p in a^:", "    if t: print(p.n)"]) ==
  some ["move 1", "move 1", "1", "del 1"]
#guard printed ("var t = True" :: lists ++ ["for p in a^: print(t and p.n > 0)"]) ==
  some ["move 1", "move 1", "del 1", "True"]
#guard printed (lists ++ ["for p in a^:", "    if p.n > 0: print(0)"]) == some ["move 1", "del 1", "0"]
-- Loops inside one another.
#guard printed (numbers ++ ["for a, b in zip(xs, range(1)):", "    for p in zip(xs, range(1)): print(a, b, p[0])"]) ==
  some ["5 0 5"]

-- With equal costs neither version wins.
#guard rejection (lists ++ ["for p in zip(a, a^, b^): print(0)"]) matches some (.ambiguousCall _)
#guard rejection ["for p in zip(): print(0)"] matches some (.ambiguousCall _)
#guard rejection ["for p in enumerate(5): print(0)"] matches some (.noMatchingInit _)

-- The names of a loop may not change.
#guard rejection (numbers ++ ["for i, x in enumerate(xs): x += 1"]) matches some (.immutablePlace ..)
#guard rejection (numbers ++ ["for p in enumerate(xs): p[1] += 1"]) matches some (.immutablePlace ..)
#guard printed (numbers ++ ["for var i, x in enumerate(xs):", "    x += i", "    print(x)"]) == some ["5", "7", "9"]

-- An iterator of others is a value too (#1825).
#guard printed (numbers ++ ["var it = enumerate(xs)", "for i, x in it: print(i, x)"]) == some ["0 5", "1 6", "2 7"]

-- Two arguments of one `zip` may both read a list, and neither may change it.
#guard rejection (numbers ++ ["for a, b in zip(xs, xs[1:]): print(a, b)"]) matches some (.argumentExclusivity _)
#guard rejection (numbers ++ ["for a, b in zip(xs, enumerate(xs)): print(a)"]) matches some (.argumentExclusivity _)
#guard printed (numbers ++ ["for a, b in zip(xs, map(xs, half)): print(a, b)"]) == some ["5 2.5", "6 3.0", "7 3.5"]

-- A tuple taken apart moves as a whole. A name that is used has its element
-- by that move, and one that is not moves its element again.
#guard printed ["print(\"--\")", "var a, b = two()", "print(a.n, b.n)"] ==
  some ["move 1", "move 2", "move 1", "move 2", "1 2", "del 2", "del 1"]
#guard printed ["print(\"--\")", "var a, b = two()", "print(b.n)"] ==
  some ["move 1", "move 2", "move 1", "move 2", "move 1", "del 1", "2", "del 2"]
#guard printed ["var t = True", "print(\"--\")", "var a, b = two()", "if t: print(a.n)", "print(b.n)"] ==
  some ["move 1", "move 2", "move 1", "move 2", "move 1", "1", "del 1", "2", "del 2"]
#guard printed ["var t = (M(1), M(2))", "print(\"--\")", "var a, _ = t^", "print(a.n)"] ==
  some ["move 1", "move 2", "del 2", "1", "del 1"]

end MojoGrimoireTest.Parse.Iterators
