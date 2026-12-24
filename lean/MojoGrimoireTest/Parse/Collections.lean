import MojoGrimoire.Driver.Main

/-!
Tests of counters, deques, linked lists, heaps and sets of small numbers
(#2061): how one is made and changed, which copies and moves that takes, and
what is rejected. Each expected outcome is the compiler's (the pinned
nightly), as the folders of `tests/sweep/` for these types record it.
-/

namespace MojoGrimoireTest.Parse.Collections

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program of the declarations `pre` and a `main` whose body is `body`. -/
private def program (body pre : List String) : Except SyntaxError Program :=
  parse ("\n".intercalate ("from std.collections import BinaryHeap, BitSet, Counter, Deque, LinkedList" :: pre ++
    "def main() raises:" :: body.map ("    " ++ ·)))

/-- Runs the program of `body` after `pre`; a syntax error gives `none`. -/
private def runMain (body : List String) (pre : List String := []) : Option Outcome :=
  match program body pre with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match program body [] with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

/-- A struct that prints its copies, moves and comparisons. -/
private def noisy : List String :=
  ["struct N(Copyable, Comparable, Hashable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)", "        self.n = copy.n",
    "    def __init__(out self, *, deinit move: Self):", "        print(\"move\", move.n)", "        self.n = move.n",
    "    def __eq__(self, o: Self) -> Bool:", "        return self.n == o.n",
    "    def __lt__(self, o: Self) -> Bool:", "        print(\"lt\", self.n, o.n)", "        return self.n < o.n"]

-- A counter counts its keys; a missing one counts 0 and is not added.
#guard runMain ["var c = Counter[Int](3, 1, 3, 2)", "print(c, c[3], c[9], len(c), c.total())", "c[9] += 2",
    "print(c.elements(), Counter(\"a\", \"b\", \"a\"))"] ==
  some (.finished ["{3: 2, 1: 1, 2: 1} 2 0 3 4", "[3, 3, 1, 2, 9, 9] {a: 2, b: 1}"])

-- The operators leave out what is not positive; `+=` may stop too early.
#guard runMain ["var c = Counter[Int](3, 1, 1)", "c[7] = -2", "print(+c, -c, c + Counter[Int](3))",
    "for t in c.most_common(2):", "    print(t[0], t[1])"] ==
  some (.finished ["{1: 2, 3: 1} {7: 2} {3: 2, 1: 2}", "1 2", "3 1"])

-- A deque of four places doubles when the fourth element fills it, and halves again.
#guard runMain ["var d = Deque[N](capacity=2, min_capacity=2)", "d.append(N(1))", "print(\"--\")", "d.append(N(2))", "print(\"--\")",
    "var a = d.pop()", "print(\"--\", a.n)"] noisy ==
  some (.finished ["move 1", "--", "move 2", "move 1", "move 2", "--", "move 2", "move 1", "move 2", "-- 2"])

-- With `maxlen` the other end loses its element.
#guard runMain ["var d = Deque[Int](maxlen=2)", "for i in range(4):", "    d.append(i)", "print(d, d[0])", "d.appendleft(9)",
    "for x in reversed(d):", "    print(x)", "d.rotate(1)", "print(d + d, repr(d))"] ==
  some (.finished ["[2, 3] 2", "2", "9", "[2, 9] Deque[SIMD[DType.int, 1]]([Int(2), Int(9)])"])

-- An element of a linked list moves on its way in and out only.
#guard runMain ["var d = LinkedList[N]()", "d.append(N(1))", "d.prepend(N(2))", "d.reverse()", "print(\"--\", d.get_nth(0).n)",
    "var a = d.pop()", "print(\"--\", a.n)"] noisy ==
  some (.finished ["move 1", "move 2", "move 2", "-- 1", "move 2", "move 2", "-- 2"])

-- A heap asks only `<`, and gives the greatest first.
#guard runMain ["var h = BinaryHeap[Int]()", "for x in [5, 1, 4, 2, 3]:", "    h.push(x)", "print(h.peek())", "while len(h) > 0:",
    "    print(h.pop())"] == some (.finished ["5", "5", "4", "3", "2", "1"])

-- A set of small numbers.
#guard runMain ["var b = BitSet[10]()", "b.set(3)", "b.set(7)", "b.toggle(3)", "print(b, len(b), b.test(7), b.size)",
    "print(repr(BitSet[8](resized_from=b)))"] == some (.finished ["{7} 1 True 10", "BitSet[8]({7})"])

-- None of these is copied implicitly, and an index of a deque is not negative.
#guard rejection ["var d = Deque[Int](1, 2)", "var e = d", "print(d)"] matches some (.implicitCopy ..)
#guard rejection ["var c = Counter[Int](1, 2)", "var e = c", "print(c)"] matches some (.implicitCopy ..)
#guard rejection ["var d = Deque[Int](1, 2)", "print(d[-1])"] matches some (.negativeIndex _)

end MojoGrimoireTest.Parse.Collections
