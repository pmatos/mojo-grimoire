import MojoGrimoire.Driver.Main

/-!
Tests of values that a program puts into raw memory (#1822). The rule is checked by the
probes `pv_*` of `tests/sweep/memory-library/`; each output is the pinned compiler's.
-/

namespace MojoGrimoireTest.Interp.PlacedValues

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
private def result (source : String) : Except (String × String) (List String) :=
  let bad (r : Rejection) := .error (CheckError.className r.error, r.decl)
  match parseSubset source with
  | .error (.rejected r) => bad r
  | .error (.syntax e) => .error ("syntax", e.message)
  | .error (.outside o) => .error ("outside", o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => bad r
    | .finished out => .ok out
    | _ => .error ("stopped", "")

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

-- In the bytes of an array and of a list, which go on beside it.
#guard prints "def main():
    var room = Array[UInt64, 64](fill=1)
    var at = Pointer[String, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=room)) + 80)
    at.unsafe_write(String(\"a text that is longer than the ones that lie in place\"))
    at[] += \"!\"
    print(at[], room[0], room[63], room[9], room[13])
"
  ["a text that is longer than the ones that lie in place! 1 1 1 1"]
#guard prints "struct C(Movable):
    var l: List[Int]
    var b: Int

    def __init__(out self, k: Int):
        self.l = [k]
        self.b = 0

    def __deinit__(deinit self):
        print(\"del\", self.l, self.b)


def main():
    var room = List[UInt8](length=4096, fill=1)
    var at = Pointer[C, MutUntrackedOrigin](unsafe_from_address=Int(room.unsafe_ptr()) + 1024)
    at.unsafe_write(C(3))
    at[].b = 5
    at[].l.append(4)
    print(at[].l, at[].b, len(room), room[1023], room[1056])
"
  ["[3, 4] 5 4096 1 1"]

-- In memory from the system, between numbers.
#guard prints "from std.sys import size_of
from std.ffi import external_call


def region(n: Int) -> Int:
    return external_call[\"mmap\", Int](Int(0), n, Int32(3), Int32(0x22), Int32(-1), Int(0))


struct C(Movable):
    var l: List[Int]
    var b: Int

    def __init__(out self, k: Int):
        self.l = [k]
        self.b = 0

    def __deinit__(deinit self):
        print(\"del\", self.l, self.b)


def main():
    var base = region(1 << 20)
    var at = Pointer[C, MutUntrackedOrigin](unsafe_from_address=base + 8192)
    at.unsafe_write(C(3))
    var low = Pointer[UInt32, MutUntrackedOrigin](unsafe_from_address=base)
    var high = Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=base + 8192 + size_of[C]())
    low[unsafe_offset=2047] = 7
    high[unsafe_offset=0] = 8
    high[unsafe_offset=100] = 9
    at[].b += 1
    print(low[unsafe_offset=2047], low[unsafe_offset=2046], high[unsafe_offset=0], high[unsafe_offset=100], at[].l, at[].b)
"
  ["7 0 8 9 [3] 1"]

-- A value there is replaced, and its fields have addresses.
#guard prints "from std.ffi import external_call


def region(n: Int) -> Int:
    return external_call[\"mmap\", Int](Int(0), n, Int32(3), Int32(0x22), Int32(-1), Int(0))


struct C(Movable):
    var l: List[Int]
    var b: Int

    def __init__(out self, k: Int):
        self.l = [k]
        self.b = 0

    def __deinit__(deinit self):
        print(\"del\", self.l, self.b)


def main():
    var at = Pointer[C, MutUntrackedOrigin](unsafe_from_address=region(4096) + 256)
    at.unsafe_write(C(3))
    at[] = C(4)
    print(at[].l)
    var q = Pointer[List[Int], MutUntrackedOrigin](unsafe_from_address=Int(at))
    q[].append(6)
    print(at[].l, Int(Pointer(to=at[].b)) - Int(at))
"
  ["del [3] 0", "[4]", "[4, 6] 24"]

-- The bytes move with their list, and the value too.
#guard prints "struct C(Movable):
    var l: List[Int]
    var b: Int

    def __init__(out self, k: Int):
        self.l = [k]
        self.b = 0

    def __deinit__(deinit self):
        print(\"del\", self.l, self.b)


def main():
    var room = List[UInt8](length=256, fill=1)
    var at = Pointer[C, MutUntrackedOrigin](unsafe_from_address=Int(room.unsafe_ptr()) + 64)
    at.unsafe_write(C(3))
    var other = room^
    print(at[].l, len(other), other[63])
    other[63] = 4
    print(at[].l, other[63])
"
  ["[3] 256 1", "[3] 4"]

end MojoGrimoireTest.Interp.PlacedValues
