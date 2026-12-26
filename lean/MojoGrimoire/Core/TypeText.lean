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

/-- The names of the prelude's types that are structs without parameters here,
as the name of another type writes them. -/
def preludeTypePaths : List (String × String) :=
  [("NoneType", "std.builtin.none.NoneType"), ("Error", "std.builtin.error.Error"),
   ("DType", "std.builtin.dtype.DType")]

/-- The generic type `g` of a place that a program may change (`changing`) or
not, whose elements have the type named `elem`. No origin has a text. -/
def placeTypeText (g : String) (changing : Bool) (elem : String) : String :=
  s!"{g}[{if changing then "True" else "False"}, \{}, {elem}, \{}, \{0}]"

/-- The name of the type `t`, `depth` types deep in that of another. A number
is a vector of one lane. A list or an array names the type of its elements, and
an array inside another type the type of its length too. A pointer and a view
say whether they may change what they show, and have no name while that is open (#1225).
`ofStruct` names the structs. -/
def typeText (ofStruct : Nat → Name → Option String) (depth : Nat) : Ty → Option String
  | .num t => some t.simdName
  | .bool => some "Bool"
  | .string | .str _ => some "String"
  | .list u => do pure s!"List[{← typeText ofStruct (depth + 1) u}]"
  | .array u n => do
    let length := if depth == 0 then toString n else s!"{n} : {NumTy.simdName (.int .int)}"
    pure s!"{namedInModule depth "std.collections.array" "Array"}[{← typeText ofStruct (depth + 1) u}, {length}]"
  -- `DType` is a struct that the library writes into the program.
  | .struct s => (if s == "DType" && depth ≥ 2 then none else ofStruct depth s) <|>
    if depth ≥ 2 then preludeTypePaths.lookup s else none
  | .noneType => if depth ≥ 2 then preludeTypePaths.lookup "NoneType" else none
  | .fn .. => if depth ≥ 2 then some "std.builtin._stubs.__MLIRType[<unprintable>]" else none
  | .listIter (.struct "$text") (.view _) | .listIter (.struct "$text") (.held ..) =>
    some (namedInModule depth "std.collections.string.string_span" "StringSpan" ++ "[{}, {}]")
  | .listIter t traversal => do
    if depth == 0 then
      let changing ← match traversal with
        | .view .changing | .held .changing _ => some "True"
        | .view .reading | .held .reading _ => some "False"
        | _ => none
      return s!"Span[mut={changing}, {← typeText ofStruct 1 t}]"
    let (g, changing) ← match traversal with
      | .view .changing | .held .changing _ => some (namedInModule depth "std.collections.span" "Span", true)
      | .view .reading | .held .reading _ => some (namedInModule depth "std.collections.span" "Span", false)
      | .pointer .changing _ => some (namedInModule depth "std.memory.pointer" "Pointer", true)
      | .pointer .reading _ => some (namedInModule depth "std.memory.pointer" "Pointer", false)
      | _ => none
    pure (placeTypeText g changing (← typeText ofStruct depth t))
  | _ => none

end MojoGrimoire.Core
