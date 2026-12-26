import MojoGrimoire.Core.FileText

/-!
What the library's functions make of the text of a path without looking at the
files (#2048): `normpath`, `splitroot`, `split_extension`, `expandvars` and
`expanduser` of `std.os.path`. The rule is in `tests/sweep/paths/README.md`.
-/

namespace MojoGrimoire.Core

/-- The root of the path `path`: all of the `/`s at its start if there are one or
two of them, and one `/` if there are more. -/
def pathRoot (path : String) : String :=
  let slashes := (path.toList.takeWhile (· == '/')).length
  if slashes ≤ 2 then "".pushn '/' slashes else "/"

/-- What stands after the root of the path `path`. -/
def pathRest (path : String) : String := (path.drop (pathRoot path).length).toString

/-- The names `names` of a path without those that are empty or `.`, and with
each `..` taking the name before it away. With none before it a `..` stays,
unless the path has a root. The names before are `kept`, the last one first. -/
def normalNames (rooted : Bool) (kept : List String) : List String → List String
  | [] => kept.reverse
  | x :: rest =>
    if x.isEmpty || x == "." then normalNames rooted kept rest
    else if x != ".." then normalNames rooted (x :: kept) rest
    else match kept with
      | [] => normalNames rooted (if rooted then [] else [x]) rest
      | y :: before => normalNames rooted (if y == ".." then x :: kept else before) rest

/-- The path `path` with no name that changes nothing. -/
def normalPath (path : String) : String :=
  let root := pathRoot path
  let short := root ++ "/".intercalate (normalNames (!root.isEmpty) [] ((pathRest path).splitOn "/"))
  if short.isEmpty then "." else short

/-- The extension of the path `path`: its last name from the last dot on, unless
only dots stand before that dot. -/
def pathExtension (path : String) : String :=
  match (pathName path).splitOn "." with
  | [] | [_] => ""
  | parts => if parts.dropLast.all (·.isEmpty) then "" else "." ++ parts.getLast?.getD ""

/-- The path `path` without its extension. -/
def pathStem (path : String) : String := (path.dropEnd (pathExtension path).length).toString

/-- Whether `c` is one of the characters that stand after a `$` alone and are
read with it. -/
def isSpecialVariable (c : Char) : Bool := c.isDigit || "*#$@!?-".contains c

/-- The text `cs` with the value that `value` gives for the variable after each
`$`. One with no value or an empty one stays as it is written. The library
loses text after a `${` with a special character, so there is no result then.
There are no more than `fuel` characters. -/
def withVariables (value : String → Option String) : (fuel : Nat) → (cs : List Char) → Option (List Char)
  | 0, _ | _, [] => some []
  | fuel + 1, '$' :: rest =>
    let put (name : List Char) (written rest : List Char) : Option (List Char) := do
      let text := ((value (.ofList name)).filter (!·.isEmpty)).elim written (·.toList)
      pure (text ++ (← withVariables value fuel rest))
    match rest with
    | '{' :: inner =>
      if inner.head?.any isSpecialVariable then none else
      let name := inner.takeWhile (· != '}')
      let after := inner.drop name.length
      let closing := after.take 1
      put name ('$' :: '{' :: name ++ closing) (after.drop 1)
    | c :: after =>
      let name := rest.takeWhile fun c => c.isAlphanum || c == '_'
      if isSpecialVariable c then put [] ['$', c] after else put name ('$' :: name) (rest.drop name.length)
    | [] => some ['$']
  | fuel + 1, c :: rest => (c :: ·) <$> withVariables value fuel rest

/-- The path `path` with the values of the variables that it names. -/
def System.expandVariables (s : System) (path : String) : Answer String :=
  match withVariables s.variable? (path.length + 1) path.toList with
  | some cs => .done (.ofList cs)
  | none => .outside "a `${` with a special character in `expandvars`"

/-- The path `path` with the home directory in the place of a `~` at its start,
and one `/` between the two if the directory does not end with one. A `~` with a
name stays: there are no users. -/
def System.expandHome (s : System) (path : String) : Answer String :=
  if path != "~" && !path.startsWith "~/" then .done path else
  if path.startsWith "~//" then .outside "a `~` with two `/` after it" else
  match (s.variable? "HOME").filter (!·.isEmpty) with
  | none => .outside "the home directory of a user"
  | some home =>
    if path == "~" then .done home else
    .done (home ++ (if home.endsWith "/" then "" else "/") ++ (path.drop 2).toString)

end MojoGrimoire.Core
