import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the methods of a pointer that move lanes to and from places with gaps (#1822). Each output is the pinned
compiler's for the program.
-/

namespace MojoGrimoireTest.Interp.SpreadLanes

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

/-- A program with a pointer `p` to the first of the numbers 0, 10, ..., 70, which runs `line` and writes all of them. -/
private def numbers (line : String) : List String :=
  ["def main():", "    var xs: List[Int32] = [0, 10, 20, 30, 40, 50, 60, 70]", "    var p = xs.unsafe_ptr()", "    " ++ line, "    print(xs)"]

private def pair (t : String) (a b : Nat) : String := s!"SIMD[DType.{t}, 2]({a}, {b})"

private def kept : String := "[0, 10, 20, 30, 40, 50, 60, 70]"

#guard [("p.unsafe_strided_load[width=4](2)", "[0, 20, 40, 60]"), ("(p + 7).unsafe_strided_load[4](-1)", "[70, 60, 50, 40]"),
  ("p.unsafe_strided_load[width=2](stride=3)", "[0, 30]"), (s!"p.unsafe_gather({pair "uint8" 7 1})", "[70, 10]"),
  (s!"p.unsafe_gather({pair "int64" 7 1}, mask=SIMD[DType.bool, 2](True, False))", "[70, 0]")].all fun (e, out) =>
  prints (numbers s!"print({e})") [out, kept]

#guard prints (numbers s!"p.unsafe_strided_store(val={pair "int32" 1 2}, stride=3)") ["[1, 10, 20, 2, 40, 50, 60, 70]"]

#guard prints (numbers s!"p.unsafe_scatter({pair "int64" 1 1}, {pair "int32" 5 6})") ["[0, 6, 20, 30, 40, 50, 60, 70]"]

#guard ["p.unsafe_strided_load[width=2](\"a\")", s!"p.unsafe_strided_store({pair "int64" 1 2}, 3)"].all fun e =>
  rejects (numbers s!"print({e})") (· matches .typeMismatch ..)

#guard ["p.unsafe_strided_load[width=2]()", "p.unsafe_strided_load(2)"].all fun e =>
  rejects (numbers s!"print({e})") (· matches .arityMismatch ..)

end MojoGrimoireTest.Interp.SpreadLanes
