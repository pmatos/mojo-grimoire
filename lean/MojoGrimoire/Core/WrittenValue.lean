import MojoGrimoire.Core.Callees

/-!
A value written where a declaration takes a name (#1596): among the places of
an origin, as in `ref [3] T` or `origin_of(f(x))`, where it has no place in
memory, and in a struct's list of traits, as in `struct S(1)`, where a type
with arguments, `struct S(List[Int])`, is no trait either. The declaration is
an error, but a name in the value that nothing declares is the error first.
The declaration keeps the names that the value uses and its text, in one name
that no program can write.
-/

namespace MojoGrimoire.Core

/-- What the name of a value starts with. -/
def valueMark : String := "$value:"

/-- What the name of a type with arguments in a list of traits starts with. -/
def listedTypeMark : String := "$listed:"

/-- The name under `mark` of what is written as `text`, which uses the names `xs`. -/
def spelledName (mark : String) (xs : List Name) (text : String) : Name :=
  mark ++ ",".intercalate xs ++ ":" ++ text

/-- The names that the value or the type `x` uses, and its text, when it is one
kept under `mark` (`spelledName`). -/
def spelled? (mark : String) (x : Name) : Option (List Name × String) := do
  let rest ← x.dropPrefix? mark
  match rest.toString.splitOn ":" with
  | xs :: text => some ((xs.splitOn ",").filter (· != ""), ":".intercalate text)
  | [] => none

/-- What the name of an entry with an operator in a list of traits starts with. -/
def operatorMark : String := "$operator:"

/-- The name of the entry with an operator that is written as `text`, uses the names
`xs` and has the parts `parts`, in the order in which they are read. -/
def operatorEntry (xs parts : List Name) (text : String) : Name :=
  spelledName operatorMark xs (",".intercalate parts ++ ":" ++ text)

/-- The names, the parts and the text of the entry `x`, if it is one with an operator
(`operatorEntry`). -/
def operatorEntry? (x : Name) : Option (List Name × List Name × String) := do
  let (xs, rest) ← spelled? operatorMark x
  match rest.splitOn ":" with
  | parts :: text => some (xs, parts.splitOn ",", ":".intercalate text)
  | [] => none

/-- The text of the name `x`: its own, or that of the value, the type or the
entry that it keeps, also after `not`. -/
def spelledText (x : Name) : String :=
  let (before, x) := if x.startsWith "not " then ("not ", (x.drop 4).toString) else ("", x)
  before ++ ((spelled? valueMark x <|> spelled? listedTypeMark x).map (·.2) <|> (operatorEntry? x).map (·.2.2)).getD x

/-- The value `root` of an origin, if it is one, without the names that `known` holds of. -/
def knownInOrigin (known : Name → Bool) (root : Name) : Name :=
  match spelled? valueMark root with
  | some (xs, text) => spelledName valueMark (xs.filter (!known ·)) text
  | none => root

end MojoGrimoire.Core
