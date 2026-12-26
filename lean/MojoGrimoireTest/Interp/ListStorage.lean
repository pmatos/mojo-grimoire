import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the pointers that a list gives to its own storage (#1219): what each points to, and which of them a
change of the list ends. Each verdict is the pinned compiler's for the program (`tests/sweep/pointers/`).
-/

namespace MojoGrimoireTest.Interp.ListStorage

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program whose `main` has a list `xs` of three numbers and then the lines `lines` gives: its output
or its error. A program outside the subset gives neither. -/
private def outcome (lines : List String) : Option (List String ⊕ CheckError) :=
  match parseSubset ("def main():\n    var xs: List[Int] = [1, 2, 3]\n" ++ "".intercalate (lines.map ("    " ++ · ++ "\n"))) with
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

-- One points to the first element, the other behind the last.
#guard prints ["print(xs._storage_ptr() == xs.unsafe_ptr())", "print(xs._storage_ptr()[2])",
  "print(Int(xs._unsafe_next_uninit_ptr()) - Int(xs.unsafe_ptr()))"] ["True", "3", "24"]
-- The origin of the first is the list, which growth does not end. That of the second is the elements.
#guard prints ["var p = xs._storage_ptr()", "xs.append(4)", "print(Int(p) != 0)"] ["True"]
#guard rejects ["var p = xs._unsafe_next_uninit_ptr()", "xs.append(4)", "print(Int(p) != 0)"]
  (· matches .invalidatedReference ..)
-- So neither converts to the other.
#guard rejects ["var p = xs.unsafe_ptr()", "p = xs._storage_ptr()"] (· matches .typeMismatch ..)
#guard prints ["var p = xs.unsafe_ptr()", "p = xs._unsafe_next_uninit_ptr()", "print(Int(p) != 0)"] ["True"]
-- A method without a call is no value, and an array has none of the two.
#guard rejects ["_ = xs._storage_ptr"] (· matches .unsupportedBoundMethod _)
#guard rejects ["_ = xs.unsafe_ptr"] (· matches .unsupportedBoundMethod _)
#guard rejects ["var ys: Array[Int, 1] = [1]", "_ = ys._storage_ptr()"] (· matches .unknownAttribute ..)

end MojoGrimoireTest.Interp.ListStorage
