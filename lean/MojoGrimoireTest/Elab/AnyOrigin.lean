import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of pointers to any origin and of origins through the owner of a value (#1822): how long the
variables live that a pointer may point to, and what a signature may say of them. Each verdict is the
pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Elab.AnyOrigin

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (before body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (before ++ ["def main():"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

/-- A struct whose destruction shows, and a function that takes one. -/
private def shown : List String :=
  ["struct T:", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def take(var t: T):", "    print(\"take\", t.n)"]

/-- What `main` prints that has two values and a pointer `p` to any origin, made of the first, before `body`. -/
private def lives (body : List String) : Option (List String) :=
  match outcome shown (["var a = T(1)", "var b = T(2)",
      "var p: Pointer[T, MutUnsafeAnyOrigin] = Pointer(to=a)"] ++ body) with
  | some (.finished out) => some out
  | _ => none

-- `p[]` keeps every variable alive that has a value, declared before `p` or after it.
#guard lives ["print(\"x\")", "print(p[].n)", "print(\"y\")"] == some ["x", "1", "del 2", "del 1", "y"]
#guard lives ["var c = T(3)", "print(\"x\")", "print(p[].n)", "print(\"y\")"] ==
  some ["x", "1", "del 3", "del 2", "del 1", "y"]
-- A copy of the pointer is no use of them.
#guard lives ["print(\"x\")", "var q = p", "print(\"y\")"] == some ["del 2", "del 1", "x", "y"]
-- Nor is what else only looks at the pointer: comparing, assigning, moving and dropping it.
#guard ["print(p == p)", "p = p.unsafe_offset(0)", "_ = p", "print(p.unsafe_offset(1) != p)"].all fun look =>
  (lives ["print(\"x\")", look, "print(\"y\")"]).any (·.take 3 == ["del 2", "del 1", "x"])
-- A call that is given the pointer uses them, and so does one that is given what the call gives.
#guard lives ["print(\"x\")", "var i = Int(p)", "print(\"y\")"] == some ["x", "del 2", "del 1", "y"]
#guard lives ["print(\"x\")", "var o = Optional(p)", "print(\"y\")", "_ = o"] == some ["x", "del 2", "del 1", "y"]
-- A variable that some path moved dies as if there were no pointer.
#guard lives ["if a.n == 1:", "    take(b^)", "print(\"x\")", "print(p[].n)"] == some ["take 2", "del 2", "x", "1", "del 1"]
#guard lives ["if a.n == 2:", "    take(b^)", "print(\"x\")", "print(p[].n)"] == some ["del 2", "x", "1", "del 1"]

/-- The error of a program with the struct `H`, whose members are `members`, and `body` in `main`. -/
private def fieldError (members body : List String) : Option CheckError :=
  match outcome (["struct H:"] ++ members.map ("    " ++ ·)) body with
  | some (.rejected r) => some r.error
  | _ => none

/-- Whether the error is that of a field whose type names a pointer to any origin. -/
private def pointsOut (e : Option CheckError) : Bool := e matches some (.invalidType _)

-- No struct declares a field that may point anywhere, also in an argument of its type.
#guard ["Pointer[Int, MutUnsafeAnyOrigin]", "List[Pointer[Int, ImmUnsafeAnyOrigin]]",
    "Dict[Int, Pointer[Int, MutUnsafeAnyOrigin]]"].all fun t => pointsOut (fieldError [s!"var p: {t}"] ["pass"])
-- The error comes where the field stands: before a method below it, after one above it and after `main`.
#guard pointsOut (fieldError ["var p: Pointer[Int, MutUnsafeAnyOrigin]", "def g(self):", "    var x: Int = \"a\""] ["pass"])
#guard !pointsOut (fieldError ["def g(self):", "    var x: Int = \"a\"", "var p: Pointer[Int, MutUnsafeAnyOrigin]"] ["pass"])
#guard !pointsOut (fieldError ["var p: Pointer[Int, MutUnsafeAnyOrigin]"] ["var x: Int = \"a\""])

/-- A struct with an owner of each kind, and the function `f` that gives a pointer to what the field `of` holds. -/
private def owners (conv of : String) : List String :=
  ["from std.memory import ArcPointer, OwnedPointer", "struct H(Movable):", "    var o: OwnedPointer[Int]",
   "    var c: ArcPointer[Int]", "    def __init__(out self):", "        self.o = OwnedPointer(1)",
   "        self.c = ArcPointer(1)",
   s!"def f({conv}m: H) -> Pointer[Int, origin_of(m.{of}[])]:", s!"    return Pointer(to=m.{of}[])"]

/-- Whether `main` changes what the pointer that `f` gives points to. -/
private def changes (conv of : String) : Bool :=
  outcome (owners conv of) ["var h = H()", "var p = f(h)", "p[] = 4", s!"print(h.{of}[])"] == some (.finished ["4"])

-- A signature may name what an owner holds; what an `ArcPointer` shares can change even when the owner is only read.
#guard changes "mut " "o" && changes "mut " "c" && changes "" "c"

/-- The error of a function with the parameter `prm` and the result `V[o]`, where `V` has a `[o: MutOrigin]`. -/
private def narrowed (params prm o value : String) : Bool :=
  match outcome ["@fieldwise_init", "struct V[o: MutOrigin]:", "    var p: Pointer[Int, Self.o]",
      s!"def f{params}({prm}) -> V[{o}]:", s!"    return V({value})"] ["print(1)"] with
  | some (.rejected r) => r.decl == "f" && (r.error matches .typeMismatch ..)
  | _ => false

-- An origin that a caller may not let change is none for `[o: MutOrigin]`.
#guard narrowed "" "ref a: Int" "origin_of(a)" "Pointer(to=a)"
#guard narrowed "[o: Origin]" "p: Pointer[Int, o]" "o" "p"
#guard narrowed "[o: ImmOrigin]" "p: Pointer[Int, o]" "o" "p"
#guard !narrowed "[o: MutOrigin]" "p: Pointer[Int, o]" "o" "p"

end MojoGrimoireTest.Elab.AnyOrigin
