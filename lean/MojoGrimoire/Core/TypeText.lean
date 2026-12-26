import MojoGrimoire.Core.Number
import MojoGrimoire.Core.Syntax

/-!
The names that a representation gives types (#1824), as `repr` and the field
`{!r}` of `format` write them.
-/

namespace MojoGrimoire.Core

/-- The generic type `g` of the module `path`, `depth` types deep in the name
of another: from the second on, a name says its module. -/
def namedInModule (depth : Nat) (path g : String) : String := if depth ≥ 2 then path ++ "." ++ g else g

/-- The name of the type `t`, `depth` types deep in that of another. A number
is a vector of one lane. A list or an array names the type of its elements, and
an array inside another type the type of its length too. A view names whether it may
change its elements, and has no name while that is open (#1225). `ofStruct` names the
structs. -/
def typeText (ofStruct : Nat → Name → Option String) (depth : Nat) : Ty → Option String
  | .num t => some t.simdName
  | .bool => some "Bool"
  | .string | .str _ => some "String"
  | .list u => do pure s!"List[{← typeText ofStruct (depth + 1) u}]"
  | .array u n => do
    let length := if depth == 0 then toString n else s!"{n} : {NumTy.simdName (.int .int)}"
    pure s!"{namedInModule depth "std.collections.array" "Array"}[{← typeText ofStruct (depth + 1) u}, {length}]"
  | .struct s => ofStruct depth s
  | .listIter (.struct "$text") (.view _) =>
    some (namedInModule depth "std.collections.string.string_span" "StringSpan" ++ "[{}, {}]")
  | .listIter u (.view .changing) => do pure s!"Span[mut=True, {← typeText ofStruct (depth + 1) u}]"
  | .listIter u (.view .reading) => do pure s!"Span[mut=False, {← typeText ofStruct (depth + 1) u}]"
  | _ => none

end MojoGrimoire.Core
