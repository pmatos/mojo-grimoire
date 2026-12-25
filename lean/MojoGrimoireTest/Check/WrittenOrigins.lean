import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what a program may write as an origin, of an index in an origin, and of methods that a call names by
their struct when that has origin parameters (#1822). Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Check.WrittenOrigins

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations that the programs below use: a struct with an origin parameter and its static methods, and
one with a list. -/
private def declarations : List String :=
  ["@fieldwise_init", "struct V[o: Origin]:",
   "    var p: Pointer[Int, Self.o]",
   "    @staticmethod", "    def two() -> Int:", "        return 2",
   "    @staticmethod", "    def make(p: Pointer[Int, Self.o]) -> Self:", "        return Self(p)",
   "    @staticmethod", "    def of(ref [Self.o] a: Int) -> Self:", "        return Self(Pointer(to=a))",
   "    def own(self) -> Int:", "        return Self.two()"]

/-- What the program with the declarations `before` and the body `body` of `main` gives: its output or its
error. A program outside the subset gives neither. -/
private def outcome (body : List String) (before : List String := []) : Option (List String ⊕ CheckError) :=
  let main := ["def main():", "    var a = 3", "    var b = 4"] ++ body.map ("    " ++ ·)
  match parseSubset ("\n".intercalate (declarations ++ before ++ main) ++ "\n") with
  | .ok prog => match run prog 100000 with
    | .finished out => some (.inl out)
    | .rejected r => some (.inr r.error)
    | _ => none
  | .error (.rejected r) => some (.inr r.error)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  match outcome body before with
  | some (.inl found) => found == out
  | _ => false

private def rejects (body : List String) (e : CheckError → Bool) (before : List String := []) : Bool :=
  match outcome body before with
  | some (.inr found) => e found
  | _ => false

-- What is no origin where one is written, and as an argument of `origin_of`.
#guard ["Int", "3", "None", "String"].all fun x =>
  rejects [s!"var v: Pointer[Int, {x}] = Pointer(to=a)"] (· matches .typeMismatch ..)
#guard rejects ["var v = V[a](Pointer(to=a))"] (· matches .valueAsType _)
#guard rejects ["var v: Pointer[Int, zz] = Pointer(to=a)"] (· matches .unknownVariable _)
#guard rejects ["var v: Pointer[Int, origin_of(zz)] = Pointer(to=a)"] (· matches .unknownVariable _)
#guard rejects ["var v: Pointer[Int, origin_of(3)] = Pointer(to=a)"] (· matches .escapingReference ..)

/-- A method whose result has the origin of the element of a list at the index `i`. -/
private def indexed (i : String) : List String :=
  ["struct W:", "    var xs: List[Int]", "    var k: Int",
   "    def __init__(out self):", "        self.xs = [1, 2]", "        self.k = 1",
   s!"    def at(ref self, i: Int, t: String) -> ref [self.xs[{i}]] Int:", "        return self.xs[i]"]

/-- What a store through the result of that method gives. -/
private def store : List String := ["var w = W()", "w.at(1, \"a\") = 5", "print(w.xs[1])"]

-- The index of an origin is not read, but it has a type that an index may have.
#guard ["i", "0", "9", "self.k"].all fun i => prints store ["5"] (indexed i)
#guard rejects store (· matches .noMatchingMethod ..) (indexed "t")
#guard rejects store (· matches .unknownVariable _) (indexed "zz")

-- The origin that a call gives the struct is that of `Self.o` in the signature of the method.
#guard prints ["print(V[origin_of(a)].make(Pointer(to=a)).p[], V[origin_of(a)].two())"] ["3 2"]
#guard rejects ["var v = V[origin_of(a)].make(Pointer(to=b))"] (· matches .typeMismatch ..)
#guard rejects ["var v = V[origin_of(b)].of(a)"] (· matches .typeMismatch ..)
#guard prints ["var v = V[origin_of(a, b)].make(Pointer(to=a))", "v = V[origin_of(a, b)].make(Pointer(to=b))",
  "print(v.p[])"] ["4"]

-- Without one, the arguments give it, and a method that takes none that says it cannot be called so.
#guard prints ["print(V.make(Pointer(to=a)).p[], V.of(b).p[])"] ["3 4"]
#guard rejects ["print(V.two())"] (· matches .arityMismatch ..)
#guard prints ["print(V(Pointer(to=a)).own())"] ["2"]

end MojoGrimoireTest.Check.WrittenOrigins
