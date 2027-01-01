import MojoGrimoire.Driver.Main

/-!
Tests of calls of C functions (#1907). The rule is checked by the probes of
`tests/sweep/c-calls/`; this is one test of each part of it. Each verdict is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Interp.Foreign

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax _) => .error "syntax"
  | .error (.outside _) => .error "outside"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "outside"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def gives (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

-- A C function takes numbers and gives one.
#guard prints "from std.ffi import external_call
def main():
    print(external_call[\"labs\", Int](-5))
"
  ["5"]

-- Its name may be a constant, and its result unused.
#guard prints "from std.ffi import external_call
comptime n = \"labs\"
def main():
    _ = external_call[n, Int](-5)
    print(external_call[n, Int](-6))
"
  ["6"]

-- `c_int` is `Int32`.
#guard prints "from std.ffi import c_int, external_call
def main():
    var x: Int32 = c_int(-7)
    print(external_call[\"abs\", c_int](x))
"
  ["7"]

-- Both names must be imported.
#guard gives "def main():
    print(external_call[\"labs\", Int](-5))
"
  "unknownVariable"

-- Two results come back as a tuple.
#guard prints "from std.ffi import external_call
def main():
    var r = external_call[\"ldiv\", Tuple[Int, Int]](-22, 7)
    print(r[0], r[1])
"
  ["-3 -1"]

-- A number wider than what C declares loses its upper bits, and a wider result too.
#guard prints "from std.ffi import external_call
def main():
    print(external_call[\"abs\", Int32](4294967291))
    print(external_call[\"labs\", Bool](256))
"
  ["5", "False"]

-- The other way round the upper bits are not defined.
#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"abs\", Int](Int32(1)))
"
  "outside"

-- Two calls of one C function pass values of the same kinds, whatever the types.
#guard prints "from std.ffi import external_call
def main():
    print(external_call[\"labs\", Int](-5))
    print(external_call[\"labs\", UInt64](UInt(6)))
"
  ["5", "6"]

#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"labs\", Int](-5))
    print(external_call[\"labs\", Int](Int32(-5)))
"
  "conflictingSignature"

#guard prints "from std.ffi import external_call
def main():
    print(external_call[\"labs\", UInt32](5))
    print(external_call[\"labs\", Int32](6))
"
  ["5", "6"]

#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"labs\", UInt16](5))
    print(external_call[\"labs\", Int16](6))
"
  "conflictingSignature"

-- `print` calls `close`.
#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"close\", Int](-1))
"
  "conflictingSignature"

-- Mojo's `getenv` calls the one of C, and takes a number.
#guard gives "from std.ffi import c_int, external_call
from std.os import getenv
def main():
    var t = String(\"A\")
    print(getenv(\"A\"))
    print(external_call[\"getenv\", c_int](t.unsafe_ptr()))
"
  "conflictingSignature"

-- An optional pointer passes a number, not an address.
private def optional (second : String) := s!"from std.ffi import c_char, c_int, external_call
def main():
    var t = [c_char(65), c_char(0)]
    print(Bool(external_call[\"strchr\", Optional[Pointer[c_char, MutUntrackedOrigin]]](t.unsafe_ptr(), c_int(65))))
    print(external_call[\"strchr\", {second}](t.unsafe_ptr(), c_int(66)) {if second == "Int" then "== 0" else "[]"})
"

#guard prints (optional "Int") ["True", "True"]

#guard gives (optional "Pointer[c_char, MutUntrackedOrigin]") "conflictingSignature"

#guard prints "from std.ffi import external_call
def main():
    print(external_call[\"close\", Int32](Int32(-1)))
"
  ["-1"]

-- A function that nothing calls does not count.
#guard prints "from std.ffi import external_call
def f():
    print(external_call[\"labs\", Int](Int32(-5)))
def main():
    print(external_call[\"labs\", Int](-5))
"
  ["5"]

-- That is the last error looked for.
#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"labs\", Int](-5))
    print(external_call[\"labs\", Int](Int32(-5)))
    var x: Int
    print(x)
"
  "uninitializedUse"

-- A `String` is no argument, nor a result.
#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"labs\", Int](String(\"a\")))
"
  "violatedConstraint"

#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"labs\", String](5))
"
  "typeMismatch"

-- A C function without a definition is outside the subset.
#guard gives "from std.ffi import external_call
def main():
    print(external_call[\"getpgrp\", Int32]())
"
  "outside"

-- A text for C, and the number of the last error.
#guard prints "from std.ffi import c_int, c_size_t, external_call, get_errno
def main():
    var s = String(\"-0x2az\")
    print(external_call[\"strlen\", c_size_t](s.as_c_string_span()))
    print(external_call[\"strtol\", Int](s.as_c_string_span(), Int(0), c_int(16)))
    print(external_call[\"close\", c_int](c_int(99)), get_errno())
"
  ["6", "-42", "-1 Bad file descriptor"]

-- Calls agree on the arguments that they say are fixed, and on their number.
#guard prints "from std.ffi import c_int, c_size_t, external_call
def main():
    var o = List[UInt8](length=9, fill=0)
    var p = o.unsafe_ptr()
    print(external_call[\"snprintf\", c_int, num_fixed_args=3](p, c_size_t(9), \"%d\".as_c_string_span(), c_int(7)))
    print(external_call[\"snprintf\", c_int, num_fixed_args=3](p, c_size_t(9), \"%.2f\".as_c_string_span(), Float64(7)))
"
  ["1", "4"]

#guard gives "from std.ffi import c_int, c_size_t, external_call
def main():
    var o = List[UInt8](length=9, fill=0)
    var p = o.unsafe_ptr()
    print(external_call[\"snprintf\", c_int, num_fixed_args=3](p, c_size_t(9), \"%d\".as_c_string_span(), c_int(7)))
    print(external_call[\"snprintf\", c_int](p, c_size_t(9), \"%d\".as_c_string_span(), c_int(7)))
"
  "conflictingSignature"

-- A thread that sleeps lets the others go on, so it can wait for one (#2069).
private def threaded (body : String) : String := "from std.atomic import Atomic
from std.ffi import c_int, external_call
from std.time import sleep
def w(x: Int) abi(\"C\") -> Int:
    ref ready = Pointer[Atomic[Int64], MutUntrackedOrigin](unsafe_from_address=x)[]
" ++ body ++ "    return 7
def main():
    var ready = Atomic[Int64](0)
    var t = UInt64(0)
    var r = 0
    print(external_call[\"pthread_create\", c_int](Pointer(to=t), Int(0), w, Int(Pointer(to=ready))))
    ready.store(1)
    print(external_call[\"pthread_join\", c_int](t, Pointer(to=r)), r)
    print(ready.load())
"

#guard prints (threaded "    for _ in range(3):
        sleep(0.001)
    ready.store(2)
") ["0", "0 7", "2"]

#guard prints (threaded "    while ready.load() == 0:
        sleep(0.001)
") ["0", "0 7", "1"]

-- The number of a thread is outside the subset once there are several.
#guard (parseSubset (threaded "    _ = external_call[\"pthread_self\", UInt64]()
")).toOption.map (run · 100000) matches some (.outside "`pthread_self` with several threads" _)

end MojoGrimoireTest.Interp.Foreign
