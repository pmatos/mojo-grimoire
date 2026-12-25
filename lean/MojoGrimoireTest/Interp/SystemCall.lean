import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of calls of the system by the instruction for them (#1907). The rule is
checked by the probes of `tests/sweep/system-calls/`; this is one test of each
part of it. Each outcome is the pinned compiler's, except where one is outside
the subset.
-/

namespace MojoGrimoireTest.Interp.SystemCall

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

private def pre : String := "from std.sys import inlined_assembly
def sc(n: Int, a: Int = 0, b: Int = 0, c: Int = 0, d: Int = 0, e: Int = 0, f: Int = 0) -> Int:
    return inlined_assembly[\"syscall\", Int, constraints=\"={rax},{rax},{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11},~{memory}\"](n, a, b, c, d, e, f)
def opened(path: String) -> Int:
    var p = path.copy()
    var fd = sc(257, -100, Int(p.as_c_string_span().ptr()), 0)
    _ = p^
    return fd
def at(a: Int) -> Pointer[Int, MutUntrackedOrigin]:
    return Pointer[Int, MutUntrackedOrigin](unsafe_from_address=a)
"

private def system : System := { files := #[(["a.txt"], "hello, world\n".toUTF8)] }

/-- How the program with the statements `body` in `main` ends. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset (pre ++ "def main():\n" ++ String.join (body.map ("    " ++ · ++ "\n")))).toOption.map
    fun p => (runIn p system 100000).1

private def prints (body out : List String) : Bool := outcome body == some (.finished out)

/-- Whether the program is outside the subset, before it runs or then. -/
private def isOutside (body : List String) : Bool :=
  match outcome body with
  | some (.outside ..) | none => true
  | _ => false

-- An error is the negative of its number.
#guard prints ["print(sc(3, 99), opened(\"no\"), opened(\"a.txt/\"), sc(257, -100, 0, 0))"] ["-9 -2 -20 -14"]

-- A file is read, moved in and mapped, at the address that the program asks for.
#guard prints
  ["var fd = opened(\"a.txt\")", "var b = List[UInt8](length=3, fill=0)",
   "print(fd, sc(8, fd, 0, 2), sc(8, fd, 7, 0), sc(0, fd, Int(b.unsafe_ptr()), 3), b)",
   "var a = sc(9, 1 << 37, 13, 1, 2, fd)", "print(a == 1 << 37, sc(28, a, 13, 2), sc(3, fd), at(a)[] % 256)",
   "print(sc(11, a, 13))"]
  ["3 13 7 3 [119, 111, 114]", "True 0 0 104", "0"]

-- Memory is at the wanted address or, with the flag for it, not there at all.
#guard prints
  ["var a = sc(9, 0x60000000, 8192, 3, 0x104022, -1)", "at(a)[] = 5",
   "print(a == 0x60000000, sc(9, a + 4096, 4096, 3, 0x104022, -1), sc(9, a, 4096, 3, 0x22, -1) == a)",
   "print(sc(11, a, 8192), sc(9, a, 4096, 3, 0x104022, -1) == a)", "print(at(a)[])"]
  ["True -17 False", "0 True", "0"]

-- New memory between two parts of older memory leaves both as they are.
#guard prints
  ["var a = sc(9, 0x60000000, 3 * 4096, 3, 0x22, -1)", "at(a)[] = 1", "at(a + 8192)[] = 3",
   "print(sc(11, a + 4096, 4096), sc(28, a, 3 * 4096, 0), sc(9, a + 4096, 4096, 3, 0x104022, -1) == a + 4096)",
   "at(a + 4096)[] = 2", "print(at(a)[], at(a + 4096)[], at(a + 8192)[], sc(28, a, 3 * 4096, 0))"]
  ["0 -12 True", "1 2 3 0"]

-- The registers may be named in any order, and two calls may pass different types.
#guard prints
  ["print(inlined_assembly[\"syscall\", Int32, constraints=\"={rax},{rdi},0,~{memory},~{rcx},~{r11}\"](UInt64(99), Int32(3)), sc(3, 99))"]
  ["-9 -9"]

-- The program has a number, always the same one.
#guard prints ["print(sc(39) > 0, sc(39) == sc(39))"] ["True True"]

-- Another call, another text and a register that is missing are outside the subset.
#guard isOutside ["print(sc(40))"]
#guard isOutside ["print(inlined_assembly[\"nop\", Int, constraints=\"={rax},{rax}\"](3))"]
#guard isOutside ["print(inlined_assembly[\"syscall\", Int, constraints=\"={rax},{rax},~{memory},~{rcx},~{r11}\"](3))"]
#guard isOutside ["print(inlined_assembly[\"syscall\", Int, constraints=\"={rax},{rax},{rdi}\"](3, 99))"]

end MojoGrimoireTest.Interp.SystemCall
