import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what lists, arrays, tuples and optional values that hold pointers and views can do: how they compare,
their hashes and the trait `RegisterPassable` (#1822). Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Check.HeldTraits

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program of the lines `lines` gives: its output or its error. A program outside the subset gives
neither. -/
private def outcome (lines : List String) : Option (List String ⊕ CheckError) :=
  match parseSubset ("\n".intercalate lines ++ "\n") with
  | .ok prog => match run prog 100000 with
    | .finished out => some (.inl out)
    | .rejected r => some (.inr r.error)
    | _ => none
  | .error (.rejected r) => some (.inr r.error)
  | .error _ => none

private def prints (lines out : List String) : Bool :=
  match outcome lines with
  | some (.inl found) => found == out
  | _ => false

private def rejects (lines : List String) (e : CheckError → Bool) : Bool :=
  match outcome lines with
  | some (.inr found) => e found
  | _ => false

/-- A program that runs `uses` beside two lists. -/
private def beside (uses : List String) (more : List String := []) : List String :=
  more ++ ["def main():", "    var a: List[Int] = [1, 2]", "    var b: List[Int] = [1, 2]"] ++ uses.map ("    " ++ ·)

-- Pointers in a list or an array compare by their addresses, and an array of them has an order.
#guard prints (beside ["var x = [Pointer(to=a[0]).as_imm(), Pointer(to=a[1]).as_imm()]",
  "var y = [Pointer(to=a[1]).as_imm(), Pointer(to=a[0]).as_imm()]",
  "print(x == x, x == y, x < y, y < x)", "print(y[0] in x)"]) ["True False True False", "True"]

/-- A program that runs `use` for a list `x` of pointers that may change `a`, and one of them, `p`. -/
private def changing (use : String) : List String :=
  beside ["var x: List[Pointer[List[Int], origin_of(a)]] = [Pointer(to=a)]", "var p = Pointer(to=a)", use,
    "print(len(x))"]

-- Two arguments that may change one variable exclude each other, but not in a method that only stores the pointer.
#guard ["print(x == x)", "print(p in x)", "print(x.count(p))", "x.extend(x.copy())", "x.resize(2, p)"].all fun u =>
  rejects (changing u) (· matches .argumentExclusivity _)
#guard prints (changing "x.append(p)") ["2"]
#guard prints (changing "print(x[0] == p)") ["True", "1"]

-- A view has the hash of its length and its elements, whatever its origin, and a view of a text that of the text.
#guard prints (beside ["print(hash(Span(a)) == hash((2, 1, 2)), hash(Span(a)) == hash(Span(b)))",
  "print(hash(Optional(Span(a))) == hash((1, 2, 1, 2)))"]) ["True True", "True"]

/-- A program that gives `x` to a function that takes what passes in registers. -/
private def registers (x : String) : List String :=
  beside [s!"f({x})"] ["def f[T: RegisterPassable](x: T):", "    print(1)"]

-- An optional value passes in registers when what it holds does.
#guard ["Optional(3)", "Optional(Optional(3))", "Optional(Pointer(to=a))"].all fun x => prints (registers x) ["1"]
#guard ["Optional(String(\"a\"))", "Optional(a.copy())"].all fun x => rejects (registers x) fun _ => true

end MojoGrimoireTest.Check.HeldTraits
