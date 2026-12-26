import MojoGrimoire.Driver.Main

/-!
Tests of variables where a type stands (#1596), from the probes `va_*` of
`tests/sweep/type-places/`. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.VariableTypes

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error s!"syntax: {e.message}"
  | .error (.outside o) => .error s!"outside: {o.message}"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

/-- A program with a struct that has a field, a type, a constant and a method, and
a function whose second parameter, after `x: X`, has the type `T`. -/
private def after (X T : String) : String := s!"@fieldwise_init
struct P(Copyable):
    var v: Int
    comptime K = 4
    comptime E = Int
    def m(self) -> Int: return 1

def f(x: {X}, y: {T}):
    pass

def main():
    print(1)
"

private def fails (X T error : String) : Bool :=
  match result (after X T) with
  | .error e => e == error
  | .ok _ => false

-- A type that the type of the variable gives.
#guard (result (after "P" "x.E")).toOption == some ["1"]
#guard (result (after "List[Int]" "x.T")).toOption == some ["1"]

-- A value that only the running program has.
#guard ["x", "x + 1", "abs(x)"].all (fails "Int" · "valueAsType")
#guard ["x.v", "x.K", "x.m()"].all (fails "P" · "valueAsType")

-- An error of the expression itself comes first.
#guard fails "Int" "x + \"a\"" "typeMismatch"
#guard fails "Int" "x + nope" "unknownVariable"
#guard fails "Int" "x.zz" "unknownAttribute"
#guard fails "P" "x.m" "unsupportedBoundMethod"
#guard fails "Int" "x[Int]" "typeMismatch"
#guard fails "List[Int]" "x[Int]" "noMatchingMethod"
#guard fails "P" "x[0]" "notAList"

-- What follows a subscript is not looked at.
#guard ["x[0]", "x[0:1]", "x[0].MAX", "x[0].zz"].all (fails "List[Int]" · "valueAsType")

end MojoGrimoireTest.Comptime.VariableTypes
