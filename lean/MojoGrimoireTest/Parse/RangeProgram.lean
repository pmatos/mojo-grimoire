import MojoGrimoire.Driver.Main
import MojoGrimoire.Print.Source

/-! Shared source checks for stored ranges and their iterators (#239). -/

namespace MojoGrimoireTest.Parse.RangeProgram

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Print

def program (body : List String) (before : List String := []) (raises := false) : String :=
  let main := if raises then "def main() raises:" else "def main():"
  "\n".intercalate (before ++ [main] ++ body.map ("    " ++ ·))

def result (body : List String) (before : List String := []) (raises := false) : Option Outcome :=
  match parseSubset (program body before raises) with
  | .ok prog => some (run prog 10000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

def prints (body out : List String) (before : List String := []) (raises := false) : Bool :=
  result body before raises == some (.finished out)

def rejects (body : List String) (kind : String) (before : List String := [])
    (raises := false) : Bool :=
  match result body before raises with
  | some (.rejected r) => MojoGrimoire.Driver.CheckError.className r.error == kind
  | _ => false

def outside (body : List String) (line : Nat) (before : List String := [])
    (raises := false) : Bool :=
  match parseSubset (program body before raises) with
  | .error (.outside o) => o.line == line + before.length + 1
  | _ => false

def roundTrip (body : List String) (raises := false) : Bool :=
  match parseRaw (program body (raises := raises)) with
  | .ok prog => prog.roundTrips && !prog.print.contains '$'
  | .error _ => false

end MojoGrimoireTest.Parse.RangeProgram
