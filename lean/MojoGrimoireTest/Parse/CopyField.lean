import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a struct's field named `copy` whose values a trait makes copyable
(#429). A `Copyable`, `ImplicitlyCopyable` or `TrivialRegisterPassable`
struct gives its values the method `copy`, so a field of that name
redefines it: "invalid redefinition of 'copy'", `duplicate`, which the
pin reports where it resolves the struct's declaration, whether or not a
value copies anything. A struct that only moves gives no `copy`: its
field is accepted, and `p.copy()` or `p.copy(1)` calls the field, which
has no `__call__`, `missingMethod`. The guards pin where the clash comes
among the compiler's errors, probed on the nightly
1.3.0.dev2026111905: after the struct's fields, its initializers'
signatures and any repeat of the fieldwise initializer, before its other
methods and every body, and where an earlier struct resolves it through a
list. Suite programs in `tests/conformance/rejected/field_copy_*` and
`tests/conformance/order/type_copy_field_*` hold the same shapes.
-/

namespace MojoGrimoireTest.Parse.CopyField

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether the program whose lines are `ls` is read and its run finishes:
the checker accepts it. -/
private def accepted (ls : List String) : Bool :=
  match runLines ls with
  | some (.finished _) => true
  | _ => false

/-- `struct S` conforming to `traits`, its fields `fs`, then `main` printing
`1`. -/
private def simple (traits : String) (fs : List String) : List String :=
  ["@fieldwise_init", s!"struct S({traits}):"] ++ fs.map ("    " ++ ·) ++
    ["def main():", "    print(1)"]

/-- The clash of a field named `copy` of a struct that a trait makes
copyable, reported at the struct's declaration. -/
private def clash : Option Outcome := some (.rejected ⟨"S", .duplicate "copy"⟩)

-- A field `copy` redefines the method the trait gives, used or not, and
-- however the value is copied.
#guard runLines (simple "Copyable" ["var copy: Int"]) == clash
#guard runLines (simple "ImplicitlyCopyable" ["var copy: Int"]) == clash
#guard runLines (simple "TrivialRegisterPassable" ["var copy: Int"]) == clash
#guard runLines (simple "Movable, Copyable" ["var copy: Int"]) == clash
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var copy: Int",
  "def main():", "    var s = S(1)", "    var t = s.copy()", "    print(t)"] == clash
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var copy: Int",
  "def main():", "    var s = S(1)", "    var t = s.copy(1)", "    print(t)"] == clash
#guard runLines ["@fieldwise_init", "struct S(ImplicitlyCopyable):", "    var copy: Int",
  "def main():", "    var s = S(1)", "    var t = s", "    print(t.copy)"] == clash

-- A field of another name, and the copy initializer's own name, are no
-- clash.
#guard accepted (simple "Copyable" ["var __copyinit__: Int"])
#guard accepted (simple "Copyable" ["var __moveinit__: Int"])
#guard accepted (simple "Copyable" ["var __del__: Int"])
#guard accepted (simple "Copyable" ["var __deinit__: Int"])
#guard accepted (simple "ImplicitlyCopyable" ["var copy_: Int"])

-- A struct that only moves has no `copy` method: its field is the field
-- that `p.copy()` calls, and `Int` has no `__call__`.
#guard accepted (simple "Movable" ["var copy: Int"])
#guard runLines ["@fieldwise_init", "struct S(Movable):", "    var copy: Int",
  "def main():", "    var s = S(1)", "    var t = s.copy()", "    print(t)"]
  == some (.rejected ⟨"main", .missingMethod .int "__call__"⟩)
#guard runLines ["@fieldwise_init", "struct S(Movable):", "    var copy: Int",
  "def main():", "    var s = S(1)", "    var t = s.copy(1)", "    print(t)"]
  == some (.rejected ⟨"main", .missingMethod .int "__call__"⟩)

-- A method named `copy` beside a field of that name is a clash too.
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var copy: Int",
  "    def copy(self) -> Int:", "        return self.copy",
  "def main():", "    print(1)"] == clash

-- The clash comes after the struct's fields and their types.
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var z: Nope",
  "    var copy: Int", "def main():", "    print(1)"]
  == some (.rejected ⟨"S", .unknownVariable "Nope"⟩)
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    var x: Int", "    var copy: Int", "def main():", "    print(1)"]
  == some (.rejected ⟨"S", .duplicate "x"⟩)

-- And after the signatures of its initializers, whose errors come before
-- it whatever their place in the source.
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var copy: Int",
  "    def __init__(out self, y: Nope):", "        self.copy = y",
  "def main():", "    print(1)"]
  == some (.rejected ⟨"S", .unknownVariable "Nope"⟩)

-- And before its other methods and every body, and a later declaration's
-- error.
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var copy: Int",
  "    def m(self) -> Int:", "        print(zz)", "        return 1",
  "def main():", "    print(1)"] == clash
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var copy: Int",
  "def f():", "    print(zz)", "def main():", "    print(1)"] == clash
#guard runLines ["struct A:", "    var bs: List[S]",
  "    def __init__(out self):", "        self.bs = List[S]()",
  "def f():", "    print(zz)", "@fieldwise_init", "struct S(Copyable):",
  "    var copy: Int", "def main():", "    print(1)"] == clash
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var copy: Int",
  "    def __init__(self):", "        pass", "def main():", "    print(1)"]
  == some (.rejected ⟨"S", .invalidSelf "__init__"⟩)

-- And before the check of the copy initializer that the compiler
-- synthesizes.
#guard runLines ["@fieldwise_init", "struct S(ImplicitlyCopyable):",
  "    var copy: List[Int]", "def main():", "    print(1)"] == clash

end MojoGrimoireTest.Parse.CopyField
