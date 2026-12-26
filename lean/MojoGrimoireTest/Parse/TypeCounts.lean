import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of calls that give a type another number of arguments in brackets than it has
parameters (#1600), and of members of types where a type stands (#1596). Each expected outcome is the compiler's (the pinned nightly), recorded for
the same programs in `tests/sweep/type-places`.
-/

namespace MojoGrimoireTest.Parse.TypeCounts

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

-- Empty brackets leave the parameters to the arguments.
#guard prints ["print(Optional[](3).value())"] ["3"]
#guard prints ["print(Span[]([1]))"] ["[1]"]
#guard prints ["print(max[](1, 2), len[]([1]))"] ["2 1"]
#guard rejects ["print(List[]())"] "noMatchingInit"
#guard rejects ["print(Dict[]())"] "noMatchingInit"

-- Fewer arguments than parameters fit no initializer.
#guard rejects ["print(Array[Int](1))"] "noMatchingInit"
#guard rejects ["print(Dict[Int]())"] "noMatchingInit"
#guard rejects ["print(Array[Int](nosuch))"] "unknownVariable"

-- More of them are an error before the arguments of the call are.
#guard rejects ["print(List[Int, Int](nosuch))"] "arityMismatch"
#guard rejects ["var x: Array[Int, 3, 4] = [1]"] "arityMismatch"
#guard rejects ["print(Int[](3))"] "arityMismatch"
#guard rejects ["print(Int[](nosuch))"] "arityMismatch"

-- The right number of them, whatever they are.
#guard prints ["var x = Optional[Int if True else String](3)", "print(x.value())"] ["3"]
#guard prints ["print(len(Set[Int](1, 2)))"] ["2"] ["from std.collections import Set"]
#guard rejects ["print(Set())"] "unknownVariable"

/-- A function with a parameter of the type `t`. -/
private def takes (t : String) : List String := [s!"def f(x: {t}):", "    pass"]

-- A member of a type of the library where a type stands.
#guard prints ["var x: List[List[String].T].T = \"a\"", "print(x)"] ["a"]
#guard prints ["print(1)"] ["1"] (takes "Array[Int, 2].T")
#guard rejects ["print(1)"] "arityMismatch" (takes "List.T")
#guard ["Int.MAX", "String.upper", "List.append", "Optional[Int].value"].all
  (rejects ["print(1)"] "valueAsType" <| takes ·)
#guard ["Int.__init__", "String.strip", "List[Int].pop"].all (rejects ["print(1)"] "ambiguousCall" <| takes ·)
#guard ["Int.zz", "List.zz", "List[Int].zz", "Tuple[Int, Int].zz", "Int.MAX.zz"].all
  (rejects ["print(1)"] "unknownAttribute" <| takes ·)
#guard rejects ["print(1)"] "unknownVariable" (takes "List[nosuch].zz")
#guard rejects ["var x: List[Int.MAX] = []"] "typeMismatch"

end MojoGrimoireTest.Parse.TypeCounts
