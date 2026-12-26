import MojoGrimoire.Driver.Main

/-!
Tests of a method that is named without a call (#2048): it means the same for a struct with
parameters as for one without. The probes `nm_*` of `tests/sweep/own-methods/` check the rule.
-/

namespace MojoGrimoireTest.Comptime.NamedMethods

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- The class of the error of the statement `line` about a value `s` of a struct whose
name in the text has the parameters `ps`, and whose arguments are `args`. -/
private def error (ps args line : String) : Option String :=
  let source := s!"struct S{ps}(Copyable):
    def __init__(out self): pass
    def one(self) -> Int: return 1
    def two(self) -> Int: return 1
    def two(self, k: Int) -> Int: return k
    @staticmethod
    def still() -> Int: return 1
def main():
    var s = S{args}()
    {line}
"
  match parseSubset source with
  | .error (.rejected r) => some (CheckError.className r.error)
  | .error _ => some "no program"
  | .ok prog => match run prog 100000 with
    | .rejected r => some (CheckError.className r.error)
    | _ => none

private def same (line : String) (class_ : Option String) : Bool :=
  error "" "" line == class_ && error "[n: Int]" "[3]" line == class_

#guard same "print(s.one())" none
#guard same "s.one" "unsupportedBoundMethod"
#guard same "var f = s.two" "ambiguousCall"
#guard same "var f = s.still" "unsupportedBoundMethod"
#guard same "var f = s.copy" "unsupportedBoundMethod"
#guard same "print(s.one)" "typeMismatch"
#guard same "s.one = 3" "immutablePlace"
#guard same "s.three" "unknownAttribute"

end MojoGrimoireTest.Comptime.NamedMethods
