import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `Atomic[T]` (#1906): its operations, what lives and dies with it, and
what is rejected. Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/atomics/` records it.
-/

namespace MojoGrimoireTest.Parse.Atomics

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program with the import of `Atomic`, a type `T` that prints its
death, and a `main` whose body is `body`. -/
private def program (body : List String) : Except SyntaxError Program :=
  parse ("\n".intercalate (["from std.atomic import Atomic", "struct T(Movable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __deinit__(deinit self):", "        print(\"del\", self.n)"] ++
    "def main() raises:" :: body.map ("    " ++ ·)))

/-- Runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match program body with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match program body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- Adding gives the value from before, and wraps as the type of the value does.
#guard runMain ["var a = Atomic[UInt8](254)", "print(a.fetch_add(1), a.fetch_add(1), a.load())",
    "a -= 1", "a.min(9)", "a.max(4)", "print(a.fetch_sub(5), a.load())"] ==
  some (.finished ["254 255 0", "9 4"])

-- An exchange that fails writes the value to its first argument.
#guard runMain ["var a = Atomic(5)", "var e = 3", "print(a.compare_exchange(e, 8), e, a.load())",
    "print(a.compare_exchange(e, 8), e, a.load())"] ==
  some (.finished ["False 5 5", "True 5 8"])

-- An exchange compares the bits of a float: a NaN is itself, and `0.0` is not `-0.0`.
#guard runMain ["var z = 0.0", "var n = z / z", "var a = Atomic(n)", "print(a.compare_exchange(n, 0.0))",
    "var m = -0.0", "print(a.compare_exchange(m, 1.0), a.load())"] ==
  some (.finished ["True", "False 0.0"])

-- The value dies with the atomic one.
#guard runMain ["var a = Atomic(T(3))", "print(\"made\")", "_ = a^", "print(\"end\")"] ==
  some (.finished ["made", "del 3", "end"])

-- It does not copy, another type of argument fits no form, and `+=` has only one.
#guard (rejection ["var a = Atomic[Int64](1)", "var b = a", "print(b.load())"]) matches some (.implicitCopy ..)
#guard (rejection ["var a = Atomic[Int64](1)", "var i = 3", "print(a.fetch_add(i))"]) matches some (.noMatchingMethod ..)
#guard (rejection ["var a = Atomic[Bool](True)", "print(a.load())"]) matches some (.noMatchingMethod ..)

-- The name of the type calls an operation on the number behind a pointer.
#guard runMain ["var x = Int64(5)", "var p = Pointer(to=x)", "Atomic[Int64].store(p, 9)",
    "print(Atomic[Int64].load(p), Atomic[Int64].fetch_add(p, 2), x)", "Atomic[Int64].min(p, 3)", "print(x)"] ==
  some (.finished ["9 9 11", "3"])

-- It calls the methods of an `Atomic` too, and there is no `fetch_sub` on a pointer.
#guard runMain ["var a = Atomic(4)", "print(Atomic[Int].fetch_sub(a, 1), a.load())"] == some (.finished ["4 3"])
#guard (rejection ["var x = 5", "print(Atomic[Int].fetch_sub(Pointer(to=x), 2))"]) matches some (.immutablePlace ..)
#guard (rejection ["var x = Int32(5)", "print(Atomic[Int64].load(Pointer(to=x)))"]) matches some (.noMatchingInit ..)
-- An ordering may follow the name of the operation.
#guard runMain ["var x = Int64(5)", "var p = Pointer(to=x)", "Atomic[Int64].store[ordering=Ordering.release](p, 9)",
    "print(Atomic[Int64].load[ordering=Ordering.acquire](p))"] == some (.finished ["9"])


end MojoGrimoireTest.Parse.Atomics
