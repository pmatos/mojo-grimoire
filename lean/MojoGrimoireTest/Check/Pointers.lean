import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the types of pointers and of when a pointer is valid (#1822). Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Check.Pointers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (before body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (before ++ ["def main():"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

private def prints (body out : List String) (before : List String := []) : Bool :=
  outcome before body == some (.finished out)

/-- Whether `main` is rejected with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) (before : List String := []) : Bool :=
  match outcome before body with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

/-- A struct that prints when it is copied and destroyed. -/
private def value : List String :=
  ["struct T(ImplicitlyCopyable):",
   "    var n: Int",
   "    def __init__(out self, n: Int):",
   "        self.n = n",
   "    def __init__(out self, *, copy: Self):",
   "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):",
   "        print(\"del\", self.n)"]

/-- A struct that holds a view. -/
private def view : List String :=
  ["@fieldwise_init", "struct V[o: Origin]:", "    var s: Span[Int, Self.o]"]

-- One conversion widens the origin or gives up changing the target, but not both.
#guard prints ["var a = 1", "var b = 2", "var p: Pointer[Int, origin_of(a, b)] = Pointer(to=a)",
    "var q: ImmPointer[Int, origin_of(a)] = Pointer(to=a)", "print(p[], q[])"]
  ["1 1"]
#guard rejects ["var a = 1", "var b = 2", "var p = Pointer(to=a)",
    "var q: ImmPointer[Int, origin_of(a, b)] = p", "print(q[], b)"] (· matches .unprovenConstraint _)
#guard rejects ["var a = 1", "var b = 2", "var p: Pointer[Int, origin_of(b)] = Pointer(to=a)",
    "print(p[], b)"] (· matches .typeMismatch ..)
#guard rejects ["var xs: List[Int] = [1]",
    "var p: Pointer[Int, origin_of(xs)] = Pointer(to=xs[0])",
    "print(p[])"] (· matches .typeMismatch ..)
#guard prints ["var xs: Array[Int, 1] = [1]",
    "var p: Pointer[Int, origin_of(xs)] = Pointer(to=xs[0])", "print(p[])"]
  ["1"]
#guard rejects ["var a = 1", "change(Pointer(to=a).as_imm())"] (· matches .typeMismatch ..)
  ["def change(p: MutPointer[Int, _]):", "    p[] = 2"]

-- Only a pointer to a place that may change changes its target.
#guard rejects ["var a = 1", "var p = Pointer(to=a).as_imm()",
    "p[] = 2"] (· matches .immutablePlace _)
#guard rejects ["var p = Pointer(to=T(1))", "p[].n = 2"] (· matches .immutablePlace _)
  value
#guard prints ["f(1)"]
  ["1"]
  ["def f(x: Int):", "    var p = Pointer(to=x)", "    print(p[])"]

-- Every use of a pointer needs its whole origin.
#guard rejects ["var xs: List[Int] = [1]", "var p = Pointer(to=xs[0])", "xs.append(2)",
    "print(p[])"] (· matches .invalidatedReference _)
#guard prints ["var xs: List[Int] = [1]", "var p = Pointer(to=xs[0])", "xs.append(2)",
    "p = Pointer(to=xs[1])", "print(p[])"]
  ["2"]
#guard rejects ["var a = T(1)", "var p = Pointer(to=a)", "var b = a^",
    "print(p[].n)"] (· matches .uninitializedUse _)
  value

-- Pointers to one place that may change it are no two operands of one operation.
#guard rejects ["var a = 1", "var p = Pointer(to=a)",
    "two(p, p)"] (· matches .argumentExclusivity _)
  ["def two(p: MutPointer[Int, _], q: MutPointer[Int, _]):", "    p[] = q[]"]
#guard prints ["var a = 1", "var p = Pointer(to=a).as_imm()", "two(p, p)"]
  ["1 1"]
  ["def two(p: ImmPointer[Int, _], q: ImmPointer[Int, _]):", "    print(p[], q[])"]

-- An origin names what is in scope.
#guard rejects ["var a = 1",
    "var p: Pointer[Int, origin_of(nope)] = Pointer(to=a)"] (· matches .unknownVariable _)
#guard rejects ["var a = 1", "var p: Pointer[Int, a] = Pointer(to=a)"] (· matches .valueAsType _)
#guard rejects ["var a = 1", "var p = Pointer(a)"] (· matches .noMatchingInit _)
#guard rejects ["var xs: List[Int] = [1, 2]", "var p = Pointer(to=xs[1])", "var q = p - 1",
    "print(q[])"] (· matches .typeMismatch ..)

-- The type of a struct that holds a view names the elements that the view shows.
#guard rejects ["var a: List[Int] = [1]", "var v = V(Span(a))", "a.append(2)",
    "print(v.s[0])"] (· matches .invalidatedReference _) view
#guard rejects ["var a: List[Int] = [1]", "var v: V[origin_of(a)] = V(Span(a))",
    "print(v.s[0])"] (· matches .typeMismatch ..) view
#guard prints ["var a: List[Int] = [1]", "var v: V[origin_of(a[0])] = V(Span(a))",
    "print(v.s[0])"]
  ["1"] view

-- A read of one pointer of a struct uses the targets of the others too.
#guard rejects ["var a: List[Int] = [3, 4]", "var b = 5", "var v = W(Span(a), Pointer(to=b))", "var z = a^",
    "print(v.y[])"] (· matches .partiallyDestroyed .. | .uninitializedUse _)
  ["@fieldwise_init", "struct W[o: Origin, p: Origin](Copyable):", "    var x: Span[Int, Self.o]",
    "    var y: Pointer[Int, Self.p]"]

-- The origin of a pointer for a type parameter stays with the result.
#guard rejects ["var a = T(1)", "var p = same(Pointer(to=a))", "var b = a^",
    "print(p[].n)"] (· matches .uninitializedUse _)
  (value ++ ["def same[U: Copyable](x: U) -> U:", "    return x.copy()"])
#guard rejects ["var a = 1", "var b = 2", "both(Pointer(to=a), Pointer(to=b))"] (· matches .typeMismatch ..)
  ["def both[U: Copyable](x: U, y: U):", "    print(1)"]
#guard rejects ["var a = 1", "key(Pointer(to=a))"] (· matches .typeMismatch ..)
  ["def key[U: Hashable](x: U):", "    print(1)"]

end MojoGrimoireTest.Check.Pointers
