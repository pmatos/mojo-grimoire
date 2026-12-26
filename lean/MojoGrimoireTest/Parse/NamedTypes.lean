import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of the small types that every file has (#1596): `AddressSpace`, `SIMDLength`,
`CallingConvention`, `RawFileDescriptor` and `OriginSet`. Each expected outcome is the
compiler's (the pinned nightly), recorded for the same programs in `tests/sweep/library-names`.
-/

namespace MojoGrimoireTest.Parse.NamedTypes

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Print

/-- What the program of the lines `ls` prints, or the class of its error, if it is
the same when read back from its printed text. -/
private def result (ls : List String) : Option (List String ⊕ String) := do
  let text := "\n".intercalate ls ++ "\n"
  let raw ← (parseRaw text).toOption
  guard raw.roundTrips
  match readProgram text with
  | .error (.rejected r) => some (.inr (MojoGrimoire.Driver.CheckError.className r.error))
  | .error _ => none
  | .ok prog =>
    match checkProgram prog with
    | .error e => some (.inr (MojoGrimoire.Driver.CheckError.className e.error))
    | .ok _ => match run prog 100000 with
      | .finished out => some (.inl out)
      | _ => none

/-- Whether the program whose `main` has the lines `ls`, after the lines `before`,
prints `out`. -/
private def prints (ls out : List String) (before : List String := []) : Bool :=
  result (before ++ "def main():" :: ls.map ("    " ++ ·)) == some (.inl out)

/-- Whether the program whose `main` has the lines `ls`, after the lines `before`, has
an error of the class `c`. -/
private def rejects (ls : List String) (c : String) (before : List String := []) : Bool :=
  result (before ++ "def main():" :: ls.map ("    " ++ ·)) == some (.inr c)

-- An address space holds a number and prints as its name.
#guard prints ["print(AddressSpace(3), AddressSpace(9))"] ["AddressSpace.shared AddressSpace(9)"]
#guard prints ["print(Int(AddressSpace.GLOBAL), AddressSpace.CONSTANT == AddressSpace(4))"] ["1 True"]
#guard rejects ["print(AddressSpace.SHARED.value())"] "notPrintable"
#guard rejects ["var a: AddressSpace = 3"] "typeMismatch"
#guard rejects ["print(AddressSpace.x)"] "violatedConstraint"
#guard rejects ["print(AddressSpace())"] "noMatchingInit"

-- A number of lanes is computed with like an `Int`, and does not print.
#guard prints ["print(Int(SIMDLength(7) // 2), Int(SIMDLength(3) * 5 - 1))"] ["3 14"]
#guard prints ["print(SIMDLength(4) == 4, SIMDLength(4) < SIMDLength(8))"] ["True True"]
#guard rejects ["print(SIMDLength(4) + 1)"] "notPrintable"
#guard rejects ["print(SIMDLength.x)"] "unknownAttribute"

-- The others.
#guard prints ["print(CallingConvention(\"C\") == CallingConvention(\"C\"))"] ["True"]
#guard rejects ["print(CallingConvention.C)"] "unknownAttribute"
#guard rejects ["print(RawFileDescriptor())"] "notPrintable"
#guard rejects ["var r: RawFileDescriptor = 1"] "typeMismatch"
#guard rejects ["var o: OriginSet = 1"] "typeMismatch"

-- A type of the program with the same name takes its place.
#guard prints ["print(AddressSpace(4).x)"] ["4"] ["@fieldwise_init", "struct AddressSpace:", "    var x: Int"]

end MojoGrimoireTest.Parse.NamedTypes
