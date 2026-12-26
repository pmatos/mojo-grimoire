import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of memory that a program asks the system for with `mmap` (#1903, #1907).
Each outcome is the pinned compiler's, except where a program uses memory that
it gave back.
-/

namespace MojoGrimoireTest.Interp.Reserved

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- The C functions, a struct, and pointers to numbers and bytes at an address. -/
private def pre : List String :=
  ["from std.ffi import c_int, external_call", "comptime Raw = MutUntrackedOrigin",
   "struct P(Copyable, Movable):", "    var x: Int", "    var y: Int32",
   "    def __init__(out self, x: Int, y: Int32):", "        self.x = x", "        self.y = y",
   "def mp(n: Int, prot: Int = 3, fl: Int = 0x4022) -> Int:",
   "    return external_call[\"mmap\", Int](Int(0), n, c_int(prot), c_int(fl), c_int(-1), Int(0))",
   "def adv(a: Int, n: Int, w: Int) -> c_int:", "    return external_call[\"madvise\", c_int](a, n, c_int(w))",
   "def unm(a: Int, n: Int) -> c_int:", "    return external_call[\"munmap\", c_int](a, n)",
   "def at(a: Int) -> Pointer[Int, MutUntrackedOrigin]:",
   "    return Pointer[Int, MutUntrackedOrigin](unsafe_from_address=a)",
   "def byte(a: Int) -> Pointer[UInt8, MutUntrackedOrigin]:",
   "    return Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=a)"]

/-- How the program with the statements `body` in `main` ends. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (pre ++ ["def main():"] ++ body.map ("    " ++ ·)) ++ "\n")).toOption.map
    (run · 100000)

private def prints (body out : List String) : Bool := outcome body == some (.finished out)

-- New memory is zero, and starts at the start of a page. Its bytes can be read and
-- written at any type.
#guard prints
  ["var a = mp(10)", "print(a % 4096, a > 0, at(a)[], at(a + 4088)[])", "at(a + 8)[] = 258",
   "print(byte(a + 8)[], byte(a + 9)[], byte(a + 10)[], at(a + 8)[])", "byte(a + 15)[] = 1",
   "print(at(a + 8)[])", "print(unm(a, 10))"]
  ["0 True 0 0", "2 1 0 258", "72057594037928194", "0"]

-- `madvise` clears whole pages, and leaves the others.
#guard prints
  ["var a = mp(3 * 4096)", "at(a)[] = 1", "at(a + 4096)[] = 2", "at(a + 8192)[] = 3",
   "print(adv(a + 4096, 4096, 4), at(a)[], at(a + 4096)[], at(a + 8192)[])",
   "print(adv(a, 3 * 4096, 14), at(a)[])", "print(adv(a, 3 * 4096, 4), at(a)[], at(a + 8192)[])"]
  ["0 1 0 3", "0 1", "0 0 0"]

#guard prints
  ["var a = mp(3 * 4096)", "at(a)[] = 1", "at(a + 8192)[] = 3",
   "print(unm(a + 4096, 1), adv(a, 3 * 4096, 4), at(a)[], at(a + 8192)[])", "at(a + 8192)[] = 4",
   "at(a + 4088)[] = 6", "print(adv(a, 8192, 4), at(a + 4088)[], at(a + 8192)[])"]
  ["0 -1 0 0", "-1 0 4"]

-- Pages are given back one by one. A request about memory that is gone gives -1,
-- and giving it back again is no error.
#guard prints
  ["var a = mp(3 * 4096)", "at(a)[] = 1", "at(a + 8192)[] = 3",
   "print(unm(a + 4096, 1), at(a)[], at(a + 8192)[])",
   "print(adv(a, 3 * 4096, 2), adv(a, 4096, 2), adv(a + 1, 10, 2), adv(a, 0, 2), adv(a, 10, 999))",
   "print(unm(a, 3 * 4096), unm(a, 3 * 4096), adv(a, 10, 2))", "print(unm(a + 1, 10), unm(a, 0), unm(a, -5))"]
  ["0 1 3", "-1 0 -1 0 -1", "0 0 -1", "-1 -1 -1"]

-- Memory that nothing touches costs nothing, and the first use gives the type.
#guard prints
  ["var a = mp(1 << 40)", "var p = Pointer[P, Raw](unsafe_from_address=a + (1 << 39))", "print(p[].x, p[].y)",
   "p[].x = 5", "p[].y = -1", "print(p[].x, p[].y, byte(a + (1 << 39) + 8)[])", "p[] = P(7, 8)",
   "print(p[].x, p[].y, at(a + (1 << 39))[], at(a)[])", "print(unm(a, 1 << 40))"]
  ["0 0", "5 -1 255", "7 8 7 0", "0"]

-- A length of zero, no flag, no file or too much memory: there is no new memory.
#guard prints
  ["print(mp(0), mp(-1), mp(10, 3, 0x20), mp(10, 1, 2), mp(1 << 60))", "var a = mp(4096)", "var b = mp(4096)",
   "print(abs(a - b) >= 4096)", "var s = 0", "for i in range(512):", "    at(a + 8 * i)[] = i",
   "for i in range(512):", "    s += at(a + 8 * i)[]", "print(s)"]
  ["-1 -1 -1 -1 -1", "True", "130816"]

-- A use of memory that was given back stops the run.
#guard outcome ["var a = mp(10)", "at(a)[] = 1", "print(unm(a, 10))", "print(at(a)[])"]
  matches some (.failed (.noValueAt ..) _)
#guard outcome ["var a = mp(8192)", "at(a)[] = 1", "print(unm(a + 4096, 10))", "at(a + 4096)[] = 1"]
  matches some (.failed (.noValueAt ..) _)
#guard outcome ["var a = mp(4096)", "print(at(a + 4090)[])"] matches some (.failed (.noValueAt ..) _)

-- The memory of a variable is not the system's to clear or to take.
#guard outcome ["var x = 1", "print(unm(Int(Pointer(to=x)) // 4096 * 4096, 4096))"] matches some (.outside ..)
-- Clearing most of a large memory leaves the numbers beside it, and of a struct that lies
-- across the end of the pages only the bytes in them are zero.
#guard prints
  ["var a = mp(1 << 34)", "at(a)[] = 1", "at(a + 4096)[] = 2", "at(a + (1 << 34) - 4096)[] = 3",
   "print(adv(a + 4096, (1 << 34) - 8192, 4))",
   "print(at(a)[], at(a + 4096)[], at(a + (1 << 33))[], at(a + (1 << 34) - 4096)[])"]
  ["0", "1 0 0 3"]
#guard prints
  ["var a = mp(1 << 20)", "var p = Pointer[P, Raw](unsafe_from_address=a)", "for i in range(300):",
   "    p[unsafe_offset=i] = P(i, 5)", "print(adv(a + 4096, 4096, 4))",
   "print(p[unsafe_offset=255].x, p[unsafe_offset=256].x, p[unsafe_offset=299].y)"]
  ["0", "255 0 0"]


end MojoGrimoireTest.Interp.Reserved
