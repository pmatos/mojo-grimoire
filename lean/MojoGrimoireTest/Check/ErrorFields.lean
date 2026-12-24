import MojoGrimoire.Driver.Main

/-!
Tests of an `Error` as a part of another value (#2053): a field of a struct, an
element of a tuple and what an optional value holds. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Check.ErrorFields

open MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

private def prints (source : String) (out : List String) : Bool :=
  match parseSubset source with
  | .ok prog => match run prog 100000 with
    | .finished got => got == out
    | _ => false
  | .error _ => false

#guard prints "struct Failure:
    var error: Error
    def __init__(out self, var error: Error):
        self.error = error^
def main():
    var x = Failure(Error(\"a\"))
    var t = (Error(\"b\"), 2)
    var o: Optional[Error] = Error(\"c\")
    var p = o
    print(x.error, t[0], t[1], o, p.value())
" ["a b 2 c c"]

end MojoGrimoireTest.Check.ErrorFields
