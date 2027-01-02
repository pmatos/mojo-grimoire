import MojoGrimoire.Driver.Main

/-!
Tests of libraries that a program opens while it runs (#2506). The rule is checked by the
probes of `tests/sweep/dynamic-libraries/` and `tests/sweep/dynamic-calls/`; this is one test
of each part of it. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Interp.DynamicCalls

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

-- A name may be looked up in any library that is open, and the call is one of C.
#guard prints "from std.ffi import OwnedDLHandle, c_int, external_call
def main() raises:
    var h = OwnedDLHandle(\"libm.so.6\")
    print(h.call[\"floor\", Float64](2.5), h.call[\"labs\", Int](-5))
    print(h.check_symbol(\"floor\"), h.check_symbol(\"nosuch\"))
"
  ["2.0 5", "True False"]

-- `get_function` gives a value, which copies, and raises for a name that is not there.
#guard prints "from std.ffi import OwnedDLHandle, c_int, external_call
def main() raises:
    var h = OwnedDLHandle()
    var f = h.get_function[Float64](\"ceil\")
    var g = f
    print(f(1.5), g(2.5))
    try:
        _ = h.get_function[c_int](\"nosuch\")
    except e:
        print(e)
"
  ["2.0 3.0", "symbol not found: nosuch"]

-- The function borrows the handle.
#guard gives "from std.ffi import OwnedDLHandle, c_int, external_call
def main() raises:
    var h = OwnedDLHandle(\"libm.so.6\")
    var f = h.get_function[Float64](\"ceil\")
    var g = h^
    print(f(1.5))
"
  "uninitializedUse"

-- A new library for the handle leaves the function as it was.
#guard prints "from std.ffi import OwnedDLHandle, c_int, external_call
def main() raises:
    var h = OwnedDLHandle(\"libm.so.6\")
    var f = h.get_function[Float64](\"ceil\")
    h = OwnedDLHandle(\"libc.so.6\")
    print(f(1.5), h.check_symbol(\"ceil\"))
"
  ["2.0 False"]

-- A library that does not open raises.
#guard prints "from std.ffi import OwnedDLHandle, c_int, external_call
def main():
    try:
        var h = OwnedDLHandle(\"nosuch.so\")
        print(\"open\")
    except e:
        print(e)
"
  ["dlopen failed: nosuch.so: cannot open shared object file: No such file or directory"]

-- A function that the program exports comes before one of C, and only in the program itself.
#guard prints "from std.ffi import OwnedDLHandle, c_int, external_call
@export
def floor(x: Float64) abi(\"C\") -> Float64:
    return 9.0
def main() raises:
    print(OwnedDLHandle().call[\"floor\", Float64](2.5), OwnedDLHandle(\"libm.so.6\").call[\"floor\", Float64](2.5))
"
  ["9.0 2.0"]

-- A borrowed handle takes the type of the whole function.
#guard prints "from std.ffi import OwnedDLHandle, c_int, external_call
def main() raises:
    var h = OwnedDLHandle(\"libm.so.6\")
    var f = h.borrow().get_function[def(Float64) thin abi(\"C\") -> Float64](\"floor\")
    print(f(2.5), Bool(h))
"
  ["2.0 True"]

-- The data of a name is one through every handle.
#guard prints "from std.ffi import OwnedDLHandle, c_int, external_call
def main() raises:
    var h = OwnedDLHandle(\"libm.so.6\")
    h.get_symbol[c_int](\"signgam\").value()[] = 4
    print(OwnedDLHandle().get_symbol[c_int](\"signgam\").value()[], Bool(h.get_symbol[c_int](\"nosuch\")))
"
  ["4 False"]

-- The calls of C that a handle makes agree with those of the program.
#guard gives "from std.ffi import OwnedDLHandle, c_int, external_call
def main() raises:
    var h = OwnedDLHandle(\"libm.so.6\")
    print(external_call[\"dlclose\", Int](0))
"
  "conflictingSignature"

end MojoGrimoireTest.Interp.DynamicCalls
