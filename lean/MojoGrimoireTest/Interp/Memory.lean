import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of memory that a program manages itself and of shared owners (#1822):
`alloc`, `dealloc`, `Allocation`, `Layout` and `ArcPointer`. Each outcome is the
pinned compiler's, as `tests/sweep/allocations/` records it, except where a
program reads memory that holds no value.
-/

namespace MojoGrimoireTest.Interp.Memory

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The import, and a struct that prints when it is made, moved and destroyed. -/
private def pre : List String :=
  ["from std.memory import Allocation, ArcPointer, Layout, alloc, dealloc",
   "struct T(Movable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        print(\"new\", n)", "        self.n = n",
   "    def __init__(out self, *, deinit move: Self):", "        print(\"move\", move.n)", "        self.n = move.n",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]

/-- Parses the program, as the driver does. -/
private def program (before body : List String) : Option Program :=
  (parseSubset ("\n".intercalate (pre ++ before ++ ["def main() raises:"] ++ body.map ("    " ++ ·)) ++ "\n")).toOption

private def outcome (before body : List String) : Option Outcome := (program before body).map (run · 100000)

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome before body == some (.finished out)

/-- The error that the checks give for the program. -/
private def rejection (body : List String) (before : List String := []) : Option CheckError :=
  (program before body).bind fun prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none

-- A program asks for memory, writes to it through a pointer and gives it back.
#guard prints ["var a = alloc(Layout[Int](length=3))", "var p = a.unsafe_ptr()",
   "for i in range(3):", "    p.unsafe_offset(i).unsafe_write(i * i)",
   "print(len(a), p[unsafe_offset=2], a.layout())", "dealloc(a^)"]
  ["3 4 Layout[SIMD[DType.int, 1], alignment=8](length=3)"]
#guard prints ["var a = alloc[Int]({length = 1})", "a.unsafe_ptr()[] = 5", "print(a.unsafe_ptr()[])",
   "dealloc(a^)"]
  ["5"]

-- What `unsafe_leak` leaves can be taken back.
#guard prints ["var a = alloc(Layout[Int](length=2))", "var p = a^.unsafe_leak()", "p[] = 4", "print(p[])",
   "dealloc(Allocation(unsafe_owned_ptr=p, layout=Layout[Int](length=2)))"]
  ["4"]

-- A value moves into memory and out of it, and `dealloc` destroys none.
#guard prints ["var a = alloc(Layout[T](length=2))", "var p = a.unsafe_ptr()", "p.unsafe_write(T(1))",
   "p.unsafe_offset(1).unsafe_write(T(2))", "var t = p.unsafe_take_pointee()", "print(\"took\", t.n)",
   "dealloc(a^)", "print(\"end\")"]
  ["new 1", "move 1", "new 2", "move 2", "move 1", "took 1", "del 1", "end"]

-- The fields of a struct in memory can be written one by one.
#guard prints ["var a = alloc(Layout[P](length=1))", "var p = a.unsafe_ptr()", "p[].x = 4", "p[].y = 5",
   "print(p[].x, p[].y)", "dealloc(a^)"]
  ["4 5"]
  ["@fieldwise_init", "struct P(Copyable, Movable):", "    var x: Int", "    var y: Int"]

-- Memory must be given away on every path, also on that of an error.
#guard rejection ["var a = alloc(Layout[Int](length=3))", "print(len(a))"] ==
  some (.missingExplicitDestruction "a")
#guard rejection ["var a = alloc(Layout[Int](length=3))", "f()", "dealloc(a^)"]
    ["def f() raises:", "    print(\"f\")"] == some (.missingExplicitDestruction "a")
#guard rejection ["var a = alloc(Layout[Int](length=3))", "try:", "    f()", "except e:", "    print(e)", "dealloc(a^)"]
    ["def f() raises:", "    print(\"f\")"] == none
#guard rejection ["print(1)"]
    ["struct B:", "    var a: Allocation[Int]", "    def __init__(out self):",
     "        self.a = alloc(Layout[Int](length=1))", "    def __deinit__(deinit self):", "        print(2)"] ==
  some (.missingExplicitDestruction "self")
#guard rejection ["print(1)"]
    ["struct B:", "    var a: Allocation[Int]", "    def __init__(out self):",
     "        self.a = alloc(Layout[Int](length=1))"] == some (.recursiveStruct "B")

-- A pointer into memory ends with the variable that holds the memory.
#guard rejection ["var a = alloc(Layout[Int](length=1))", "var p = a.unsafe_ptr()", "dealloc(a^)", "print(p[])"] ==
  some (.uninitializedUse (.var "a"))

-- Reading memory before it is written, or after it is given back, stops the run.
#guard outcome [] ["var a = alloc(Layout[Int](length=1))", "print(a.unsafe_ptr()[])", "dealloc(a^)"]
  matches some (.outside ..)
#guard outcome [] ["var a = alloc(Layout[Int](length=1))",
    "var p = a.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()", "p[] = 1", "dealloc(a^)", "print(p[])"]
  matches some (.failed (.noValueAt ..) _)

-- A shared owner counts its copies, and the last one destroys the value.
#guard prints ["var a = ArcPointer(T(1))", "var b = a", "print(a.count(), b[].n, a is b)", "b[].n = 7",
   "print(a[].n)", "_ = a^", "print(\"one\", b.count())"]
  ["new 1", "move 1", "2 1 True", "7", "del 7", "one 1"]
#guard prints ["show(ArcPointer(3))", "print(ArcPointer(2) == ArcPointer(2), ArcPointer(5))"]
  ["4", "True 5"]
  ["def show(a: ArcPointer[Int]):", "    a[] += 1", "    print(a[])"]

-- A program with constants of its own can use what it imports.
#guard prints ["print(ArcPointer(N)[])"] ["3"] ["comptime N = 3"]

end MojoGrimoireTest.Interp.Memory
