import MojoGrimoire.Driver.Main

/-!
Tests of the copies that generic code makes (#2057). The rule is checked by the
probes `generic_copies_*` of `tests/sweep/generic-structs/`. Each verdict is the
pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.GenericCopies

open MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- A struct that tells of its copies, as they are made. -/
private def noisy : String := "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int): self.n = n
    def __init__(out self, *, copy: Self):
        print(copy.n)
        self.n = copy.n + 100
"

private def prints (source : String) (out : List String) : Bool :=
  match parseSubset (noisy ++ source) with
  | .ok prog => match run prog 100000 with
    | .finished o => o == out
    | _ => false
  | .error _ => false

-- A variable of a type parameter is copied at its last use, one of a known type moves.
#guard prints "def f[Z: ImplicitlyCopyable & Deinitable](z: Z, t: T):
    var a = z
    var b = a
    var c = t
    var d = c
def main(): f(T(1), T(5))
" ["1", "101", "5"]

-- The same where a value parameter sends the program through the pass of compile time.
#guard prints "def f[Z: ImplicitlyCopyable & Deinitable, n: Int](z: Z):
    var a = z
    var b = a
    var c = a^
def main(): f[n=2](T(1))
" ["1", "101"]

end MojoGrimoireTest.Comptime.GenericCopies
