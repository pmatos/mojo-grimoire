import MojoGrimoireGen.Statements.Errors
import MojoGrimoireGen.Statements.Runs

/-!
Tests of the generator of single statements (#1427): the two tables have a
choice for every hole, no hole is left in a statement, and the seeds give
enough different statements, so that a broken table cannot repeat one.
-/

namespace MojoGrimoireTest.Gen.Statements

open MojoGrimoireGen MojoGrimoireGen.Statements

#guard problems runs == []
#guard problems errors == []
#guard problems { runs with statements := ["print({Z})"] } == ["{Z} in print({Z})"]
#guard problems { runs with leaves := [("I", [(1, "-{I}")])], branches := [], statements := [] }
  == ["{I} in -{I}"]

/-- The statements of the seeds below 400. -/
def sample (g : Grammar) : List String :=
  (List.range 400).filterMap fun seed => runG (statement g) seed

/-- Whether `s` is a whole statement: no hole and no expression left out. -/
def whole (s : String) : Bool :=
  !s.isEmpty && !s.contains '{' && !s.contains '}' &&
    ["()", "[]", ", )", ", ]", "(, ", "[, "].all fun gap =>
      (s.replace "bump()" "bump").replace "C()" "C" |>.splitOn gap |>.length |> (· == 1)

#guard [runs, errors].all fun g => (sample g).length == 400 && (sample g).all whole
#guard [runs, errors].all fun g => (sample g).eraseDups.length > 300
#guard runG (statement runs) 7 == runG (statement runs) 7

end MojoGrimoireTest.Gen.Statements
