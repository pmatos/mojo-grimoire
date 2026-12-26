import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `MaybeUninit`, a place without a value (#1822). Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.MaybeSource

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

/-- A program that runs the lines `lines`. -/
private def program (lines : List String) : List String :=
  ["from std.memory import MaybeUninit", "", "", "def main():"] ++ lines.map ("    " ++ ·)

#guard prints (program ["var m = MaybeUninit[Int]()", "m.write(4)", "print(m.unsafe_assume_init())"]) ["4"]

#guard prints (program ["var m = MaybeUninit(String(\"a\"))", "m.unsafe_ptr()[] += \"b\"", "print(m^.unsafe_assume_init())"]) ["ab"]

-- One of several initializers makes the value that a constructor of the library is given.
#guard prints (program ["var a = Array[MaybeUninit[Int], 2](fill=MaybeUninit[Int]())", "a[1].write(3)",
  "print(a[1].unsafe_assume_init())"]) ["3"]

-- A place never destroys its value, so one whose type has a destructor must be ended by a call.
#guard rejects (program ["var m = MaybeUninit(String(\"a\"))", "print(m.unsafe_assume_init())"]) (· matches .missingExplicitDestruction ..)

end MojoGrimoireTest.Parse.MaybeSource
