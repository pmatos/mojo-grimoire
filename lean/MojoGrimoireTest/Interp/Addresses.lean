import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of programs that use addresses (#1903): numbers for places, memory read at
another type, and what stops a run. Each output is the pinned compiler's.
-/

namespace MojoGrimoireTest.Interp.Addresses

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does. A syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (before body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (before ++ ["def main():"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome before body == some (.finished out)

/-- Whether the run ends because no value is at an address. -/
private def stops (body : List String) : Bool :=
  outcome [] body matches some (.failed (.noValueAt ..) _)

/-- A struct of four numbers without gaps. -/
private def node : List String :=
  ["@fieldwise_init", "struct Node(TrivialRegisterPassable):", "    var info: UInt32",
   "    var a: UInt32", "    var b: UInt32", "    var c: UInt32"]

/-- A struct of numbers of several sizes. -/
private def mixed : List String :=
  ["@fieldwise_init", "struct Mixed(TrivialRegisterPassable):", "    var x: Float32",
   "    var y: Bool", "    var z: Int8"]

/-- A struct that prints when it is destroyed. -/
private def loud : List String :=
  ["@fieldwise_init", "struct T(Copyable, Movable):", "    var n: Int",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]

-- An address is a number, and a pointer made of it leads to the same value.
#guard prints ["var x = 5",
   "var p = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=x)))",
   "p[] += 1", "print(x, p[], Int(p) == Int(Pointer(to=x)))"]
  ["6 6 True"]
#guard prints ["var n = Node(1, 2, 3, 4)",
   "var p = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=n)) + 8)",
   "p[] = 9", "print(n.b, p[], Int(Pointer(to=n.c)) - Int(Pointer(to=n)))"]
  ["9 9 12"]
  node
#guard prints ["var n = Node(1, 2, 3, 4)", "var a = Int(Pointer(to=n))",
   "var p = Pointer[Node, MutUntrackedOrigin](unsafe_from_address=a)",
   "var q = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=a)",
   "print(p[].a, q[], Int(p) == Int(q))", "_ = n"]
  ["2 1 True"]
  node

-- The elements of a list keep their address when the list moves.
#guard prints ["var xs: List[Int] = [1, 2, 3]",
   "var p = xs.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()", "var ys = xs^",
   "p[1] = 7", "print(ys, (p + 2)[], Int(p + 2) - Int(p))"]
  ["[1, 7, 3] 3 16"]
#guard prints ["var xs: List[List[Int]] = [[1], [2, 3]]", "var a = Int(xs[1].unsafe_ptr())",
   "var ys = xs.pop()", "var p = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=a)",
   "p[] = 9", "print(ys, xs)"]
  ["[9, 3] [[1]]"]

-- `unsafe_write` destroys nothing, and `unsafe_take_pointee` leaves nothing.
#guard prints ["var xs: List[T] = [T(1), T(2)]", "var p = xs.unsafe_ptr()",
   "var t = p.unsafe_take_pointee()", "p.unsafe_write(T(3))", "p[1].n = 4",
   "p.unsafe_offset(1).unsafe_deinit_pointee()", "p.unsafe_offset(1).unsafe_write(T(5))",
   "print(t.n, len(xs))", "print(xs[0].n, xs[1].n)"]
  ["del 4", "1 2", "del 1", "3 5", "del 3", "del 5"]
  loud
#guard prints ["var xs: List[Int] = [1, 2]", "var p = xs.unsafe_ptr()", "p.unsafe_store(5)",
   "print(p.unsafe_load(), xs)"]
  ["5 [5, 2]"]

-- The sizes of types.
#guard prints ["print(size_of[Node](), align_of[Node](), size_of[Mixed](), size_of[String](), size_of[List[Node]]())",
   "comptime N = size_of[Int]() * 2", "print(N)"]
  ["16 4 8 24 24", "16"]
  (["from std.sys import size_of, align_of"] ++ node ++ mixed)

-- Memory read and written at another type.
#guard prints ["var xs: List[Int] = [258, -1]", "var p = xs.unsafe_ptr().unsafe_bitcast[UInt8]()",
   "print(p[], p[1], p[2], p[8], p[15])", "p[1] = 0", "p[8] = 0", "print(xs)"]
  ["2 1 0 255 255", "[2, -256]"]
#guard prints ["var xs: List[Node] = [Node(1, 2, 3, 4)]",
   "var p = xs.unsafe_ptr().unsafe_bitcast[UInt64]()", "print(p[], p[1])",
   "p[1] = UInt64(7) | UInt64(8) << 32", "p[] += 1",
   "print(xs[0].info, xs[0].a, xs[0].b, xs[0].c)"]
  ["8589934593 17179869187", "2 2 7 8"]
  node
#guard prints ["var xs: List[Int] = [-1, 258]", "var p = xs.unsafe_ptr().unsafe_bitcast[Node]()",
   "print(p[].info, p[].b)", "p[].b = 17", "p[].c = 1", "print(xs)"]
  ["4294967295 258", "[-1, 4294967313]"]
  node
#guard prints ["var xs: List[Mixed] = [Mixed(1.5, True, -3)]",
   "var p = xs.unsafe_ptr().unsafe_bitcast[UInt8]()", "print(p[2], p[3], p[4], p[5])",
   "p[3] = 64", "p[4] = 0", "print(xs[0].x, xs[0].y, xs[0].z)"]
  ["192 63 1 253", "6.0 False -3"]
  mixed

-- The bytes of a text, with a zero after the last one.
#guard prints ["var s = String(\"hé!\")", "var p = s.unsafe_ptr()",
   "print(p[], p[1], p[2], (p + 3)[], p[s.byte_length()])", "_ = s"]
  ["104 195 169 33 0"]
#guard prints ["var s = String(\"abc\")", "var p = s.unsafe_ptr_mut()", "p[1] = 88", "print(s)"]
  ["aXc"]

-- A view of what a pointer points to.
#guard prints ["var xs: List[Int] = [1, 2, 3, 4]", "var v = Span(unsafe_ptr=xs.unsafe_ptr() + 1, length=2)",
   "v[0] = 8", "print(len(v), v[1], xs)"]
  ["2 3 [1, 8, 3, 4]"]
#guard prints ["var xs: List[Int] = [1, 2, 3]",
   "print(cut(Pointer[Int, ImmUntrackedOrigin](unsafe_from_address=Int(xs.unsafe_ptr())), 2)[1])",
   "_ = xs"]
  ["3"]
  (["def cut(p: Pointer[Int, ImmUntrackedOrigin], n: Int) -> Span[Int, ImmUntrackedOrigin]:",
     "    return Span(unsafe_ptr=p + 1, length=n)"])

-- A function can return a reference that names no variable.
#guard prints ["var xs: List[Int] = [1, 2, 3]",
   "var t = Table(xs.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]())", "t.at(1) = 7",
   "ref r = t.at(2)", "r += 1", "print(t.at(1), xs)"]
  ["7 [1, 7, 4]"]
  (["struct Table:", "    var p: Pointer[Int, MutUntrackedOrigin]",
     "    def __init__(out self, p: Pointer[Int, MutUntrackedOrigin]):", "        self.p = p",
     "    def at(self, i: Int) -> ref[MutUntrackedOrigin] Int:",
     "        return self.p[unsafe_offset=i]"])

-- An offset has any integer type, and braces call the type that is expected.
#guard prints ["var xs: List[Int] = [1, 2, 3]", "var p = xs.unsafe_ptr()", "var k = UInt64(1)",
   "p.unsafe_offset(k)[] = 7", "print((p + k)[], p.unsafe_offset(UInt8(2))[], (p + 1).unsafe_offset(Int8(-1))[])",
   "var q: Pointer[Int, MutUntrackedOrigin] = {unsafe_from_address = Int(p + k)}", "q[] += 1", "print(xs)"]
  ["7 3 1", "[1, 8, 3]"]
#guard outcome [] ["var xs: List[Int] = [1]", "print((xs.unsafe_ptr() + 0.5)[])"] matches
  some (.rejected ⟨_, .violatedConstraint ..⟩)
#guard outcome [] ["var p: Pointer[Int, MutUntrackedOrigin] = {address = 4096}"] matches
  some (.rejected ⟨_, .noMatchingInit ..⟩)

-- The run stops where there is no value of the program at an address (ADR-2026-12-23-0624).
-- The list was destroyed.
#guard stops ["var xs: List[Int] = [1]", "var a = Int(xs.unsafe_ptr())", "_ = xs^",
   "print(Pointer[Int, MutUntrackedOrigin](unsafe_from_address=a)[])"]
-- The list has other memory now.
#guard stops ["var xs: List[Int] = [1]", "var a = Int(xs.unsafe_ptr())", "xs.reserve(100)",
   "Pointer[Int, MutUntrackedOrigin](unsafe_from_address=a)[] = 2", "print(xs)"]
-- The variable has ended.
#guard stops ["var s = String(\"a\")", "var a = Int(Pointer(to=s))", "_ = s^",
   "print(Pointer[String, MutUntrackedOrigin](unsafe_from_address=a)[])"]
-- An element that has no value yet takes one from an assignment, and cannot be read before.
#guard prints ["var xs = List[Int](unsafe_uninit_length=2)",
   "var p = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=Int(xs.unsafe_ptr()))",
   "p[] = 4", "p[unsafe_offset=1] = p[] + 1", "print(xs)"] ["[4, 5]"]
#guard outcome [] ["var xs = List[Int](unsafe_uninit_length=2)",
   "var p = Pointer[Int, MutUntrackedOrigin](unsafe_from_address=Int(xs.unsafe_ptr()))", "print(p[])",
   "print(len(xs))"] matches some (.outside ..)
-- Past the last element.
#guard stops ["var xs: List[Int] = [1]", "print(xs.unsafe_ptr()[5])"]
-- No memory at all.
#guard stops ["print(Pointer[Int, MutUntrackedOrigin](unsafe_from_address=4096)[])"]

/-- Whether the statements `body` of `main`, after `before`, print as they were written and
read back as the same program. -/
private def printsBack (body : List String) (before : List String := []) : Bool :=
  let text := "\n".intercalate (before ++ ["def main():"] ++ body.map ("    " ++ ·)) ++ "\n"
  let lines (t : String) := (t.splitOn "\n").filter (· != "")
  match parseRaw text with
  | .ok p => lines p.print == lines text && p.roundTrips
  | .error _ => false

-- A program with casts and sizes prints as it was written.
#guard printsBack ["var x = 1", "var p = MutPointer[Int, MutUntrackedOrigin].unsafe_dangling()",
  "p = Pointer(to=x).unsafe_origin_cast[MutUntrackedOrigin]()", "print(Int(p.unsafe_bitcast[UInt8]()))",
  "print(p.unsafe_mut_cast[False]().__getitem__())"]
#guard printsBack ["var p: MutPointer[Int, MutUntrackedOrigin] = {unsafe_from_address=4096}",
  "var xs: List[Int] = {length=3, fill=2}"]
#guard printsBack ["print(size_of[List[Int]](), align_of[Bool]() * 2)"] ["from std.sys import size_of, align_of"]

end MojoGrimoireTest.Interp.Addresses
