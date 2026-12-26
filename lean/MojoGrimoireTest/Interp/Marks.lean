import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of marks in the run and jumps to them (#1947). The outputs are the pinned
compiler's, as `tests/sweep/jumps` records them, but for those of the programs that the
compiler gives no single result.
-/

namespace MojoGrimoireTest.Interp.Marks

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- What each program starts with: a function that sets a mark in the buffer at
`to`, and one that jumps to it. -/
private def shared : List String :=
  ["from std.sys import llvm_intrinsic", "comptime Raw = Pointer[UInt8, MutUntrackedOrigin]",
   "comptime Words = Pointer[Int, MutUntrackedOrigin]",
   "@always_inline", "def mark(at: Words) -> Bool:",
   "    at[unsafe_offset=0] = Int(llvm_intrinsic[\"llvm.frameaddress.p0\", Raw](Int32(0)))",
   "    at[unsafe_offset=2] = Int(llvm_intrinsic[\"llvm.stacksave.p0\", Raw]())",
   "    return llvm_intrinsic[\"llvm.eh.sjlj.setjmp\", Int32](at) != 0",
   "def jump(to: Words):", "    llvm_intrinsic[\"llvm.eh.sjlj.longjmp\", NoneType](to)", "    print(\"never\")",
   "struct Note(Movable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __deinit__(deinit self):", "        print(\"end\", self.n)"]

/-- How the program ends with the declarations `decls`, whose `main` has the body
`body` after a buffer at `to`. -/
private def ends (decls body : List String) : Option Outcome :=
  let main := ["var xs = List[Int](length=16, fill=0)", "var to = Words(unsafe_from_address=Int(xs.unsafe_ptr()))"] ++
    body ++ ["print(len(xs))"]
  match parseSubset ("\n".intercalate (shared ++ decls ++ "def main():" :: main.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (runIn prog {} 100000).1
  | .error _ => none

private def prints (decls body out : List String) : Bool :=
  ends decls body == some (.finished (out ++ ["16"]))

/-- Counts down, and jumps at 0. -/
private def down : List String :=
  ["def down(to: Words, n: Int) -> Int:", "    var a = Note(n)", "    if n == 0:", "        jump(to)",
   "    return down(to, n - 1) + a.n", "def attempt(to: Words, n: Int) -> Int:", "    if mark(to):", "        return -1",
   "    if n == 1:", "        return 1", "    return down(to, n)"]

-- A jump leaves every function on the way, and none of their values ends.
#guard prints down ["print(attempt(to, 1))", "print(attempt(to, 3))", "print(attempt(to, 1))"] ["1", "-1", "1"]
-- The values of the functions further out end as always.
#guard prints down ["var b = Note(9)", "print(attempt(to, 3))", "print(b.n)"] ["-1", "9", "end 9"]
-- What was written before a jump stays, here to go on after three of them.
#guard prints [] ["var n = 0", "if mark(to):", "    print(\"again\", n)", "n += 1", "if n < 4:", "    jump(to)", "print(n)"]
  ["again 1", "again 2", "again 3", "4"]
-- Two buffers, two marks.
#guard prints ["def inner(a: Words, b: Words, n: Int) -> Int:", "    if mark(b):", "        jump(a)", "    jump(b)", "    return n"]
  ["var b = Words(unsafe_from_address=Int(xs.unsafe_ptr()) + 64)", "if mark(to):", "    print(\"outer\")", "else:",
   "    print(inner(to, b, 1))"] ["outer"]

-- A jump to a buffer that holds no mark, or not all of one.
#guard ends [] ["jump(to)"] matches some (.outside ..)
#guard ends [] ["_ = mark(to)", "to[unsafe_offset=2] = 0", "jump(to)"] matches some (.outside ..)
#guard ends [] ["_ = mark(to)", "to[unsafe_offset=1] = 0", "jump(to)"] matches some (.outside ..)
-- A value that has moved before the jump is not there after it.
#guard ends ["def take(var a: Note):", "    pass", "def f(to: Words):", "    var a = Note(1)", "    if mark(to):",
    "        print(a.n)", "        return", "    take(a^)", "    jump(to)"] ["f(to)"] matches some (.outside ..)

end MojoGrimoireTest.Interp.Marks
