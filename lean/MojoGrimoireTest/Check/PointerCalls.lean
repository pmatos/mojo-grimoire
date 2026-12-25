import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what a call may change through a pointer that it is given (#1822): the references into the
elements of a list that end, and the operations that end none. Each verdict is the pinned
compiler's for the program.
-/

namespace MojoGrimoireTest.Check.PointerCalls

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

/-- The declarations that the programs below use: a struct whose copy is one of its bits, one that is
copied by a call since it passes in registers, and a function for each. -/
private def structs : List String :=
  ["@fieldwise_init", "struct V[o: Origin](ImplicitlyCopyable):",
   "    var p: Pointer[List[Int], Self.o]", "    var n: Int",
   "@fieldwise_init", "struct R[o: Origin](RegisterPassable, ImplicitlyCopyable):",
   "    var p: Pointer[List[Int], Self.o]",
   "def first(x: Int, var v: V[_]) -> Int:", "    return x",
   "def second(x: Int, var v: R[_]) -> Int:", "    return x",
   "def zero(v: V[_]) -> Int:", "    return 0"]

/-- Whether a reference to `a[0]` is still valid after the lines `use`, where `t` is `value`. -/
private def keeps (value : String) (use : List String) : Option Bool :=
  match outcome structs (["var a: List[Int] = [3, 4]", s!"var t = {value}", "ref x = a[0]"] ++ use ++ ["print(x)"]) with
  | some (.finished out) => if out.getLast? == some "3" then some true else none
  | some (.rejected r) => if r.error matches .invalidatedReference _ then some false else none
  | _ => none

-- An operation that only looks at the pointer ends nothing; any other call that is given it does.
#guard keeps "Pointer(to=a)" ["print(t[][0], t == t, t.unsafe_offset(0) == t)"] == some true
#guard keeps "Pointer(to=a)" ["print(Pointer(to=a)[][0])"] == some true
#guard keeps "Pointer(to=a)" ["var u = t.copy()"] == some false
#guard keeps "Pointer(to=a)" ["var u: ImmPointer[List[Int], origin_of(a)] = t"] == some false
#guard keeps "Pointer(to=a).as_imm()" ["var u = t.copy()"] == some true

-- The element of a tuple is given by a call, the field of a struct is not.
#guard keeps "(Pointer(to=a), 1)" ["print(t[1])"] == some false
#guard keeps "(Pointer(to=a), 1)" ["print(len(t))"] == some false
#guard keeps "V(Pointer(to=a), 1)" ["print(t.n)"] == some true
#guard keeps "V(Pointer(to=a), 1)" ["print(zero(t))"] == some false

-- A list of pointers: `append` ends nothing, a test and a subscript do.
#guard keeps "List[Pointer[List[Int], origin_of(a)]]()" ["if t:", "    print(1)"] == some false
#guard keeps "[Pointer(to=a)]" ["var u = t[0]"] == some false
#guard keeps "List[Pointer[List[Int], origin_of(a)]]()" ["t.append(Pointer(to=a))"] == some true

-- Copies and moves that are calls.
#guard keeps "(Pointer(to=a), 1)" ["var u = t"] == some false
#guard keeps "V(Pointer(to=a), 1)" ["var u = t"] == some true
#guard keeps "(V(Pointer(to=a), 1), 1)" ["var u = t"] == some true
#guard keeps "R(Pointer(to=a))" ["var u = t"] == some false
#guard keeps "R(Pointer(to=a))" ["var u = t^"] == some true
#guard keeps "V(Pointer(to=a), 1)" ["var u = t^"] == some false

-- What a pointer leads to holds a pointer.
#guard keeps "Pointer(to=a)" ["var q = Pointer(to=t)", "print(1)"] == some false
#guard keeps "None" ["print(1)"] == some true

-- In one call: a copy for a parameter is made once all arguments are located.
#guard prints ["var a: List[Int] = [3, 4]", "var t = V(Pointer(to=a), 1)", "print(first(a[0], t))"] ["3"] structs
#guard rejects ["var a: List[Int] = [3, 4]", "var t = R(Pointer(to=a))", "print(second(a[0], t))"]
  (· matches .invalidatedReference _) structs
#guard rejects ["var a: List[Int] = [3, 4]", "var t = (Pointer(to=a), 1)", "print(a[0], t[1])"]
  (· matches .invalidatedReference _)
#guard prints ["var a: List[Int] = [3, 4]", "var t = (Pointer(to=a), 1)", "print(t[1], a[0])"] ["1 3"]

-- What is assigned is located after its index.
#guard prints ["var a: List[Int] = [3, 4]", "var t = V(Pointer(to=a), 1)", "a[zero(t)] = a[1]", "print(a[0])"]
  ["4"] structs

-- A view of lists.
#guard rejects ["var a: List[List[Int]] = [[3], [4]]", "var s = Span(a)", "ref x = a[0][0]", "print(len(s))",
    "print(x)"] (· matches .invalidatedReference _)
#guard prints ["var a: List[List[Int]] = [[3], [4]]", "var s = Span(a)", "ref x = a[0][0]", "ref y = a[1]",
    "print(s[1][0], len(y))", "print(x)"] ["4 1", "3"]

end MojoGrimoireTest.Check.PointerCalls
