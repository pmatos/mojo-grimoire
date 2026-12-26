import MojoGrimoire.Print.Type
import MojoGrimoire.Core.TextView

/-!
Function types as type arguments (#1597).

A generic function takes a function too, `gen(f)`, and its instance is then
named by the type of the function as Mojo writes it,
`gen[def(Int) thin -> Int]`. That text is read back here.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

mutual
/-- Whether the text of the type `t`, a part of a function type, says all of it:
that of a number, of `Bool`, `String`, `StringSpan` or `None`, of a struct, of a list of one of
these, and of a function that may raise or not, each of whose parameters takes one
argument. -/
def saysAll : Ty → Bool
  | .num _ | .bool | .string | .noneType => true
  | .struct s => !s.contains '$' && Print.tyText (.struct s) == s
  | .list t => saysAll t
  | t@(.listIter ..) => isTextSpan t
  | .fn ps r effect => (effect == .plain || effect == .mayRaise) && (appliedGeneric? r).isNone && saysAll r && paramsSayAll ps
  | _ => false

/-- Whether the text of each of the parameters `ps` says all of it (`saysAll`). -/
def paramsSayAll : FnParams → Bool
  | .nil => true
  | .cons x c t rest =>
    [Conv.read, .mutable, .owned].contains c && ![.variadic, .keywords].contains (typeFormal x).kind &&
      saysAll t && paramsSayAll rest
end

/-- The name of the type `t` of a function as a type argument of an instance,
the type as Mojo writes it, or `?` when that does not say all of it. -/
def functionKey (t : Ty) : String :=
  if t matches .fn .. && saysAll t then Print.tyText t else "?"

/-- What stands for the type of `None` as a type argument of an instance. No program can
write it. -/
def noneKey : String := "$None"

/-- The name of the type `t` as a type argument of an instance, which
holds a `?` for a type that no instance takes. -/
def tyKey : Ty → String
  | .num t => t.key
  | .bool => "Bool"
  | .string | .str _ => "String"
  | .struct s => s
  | .list t => s!"List[{tyKey t}]"
  | .array t n => s!"Array[{tyKey t}, {n}]"
  | t@(.listIter u (.view _)) =>
    if isTextSpan t then "StringSpan[_]" else s!"Span[{tyKey u}]"
  | .noneType => noneKey
  | t => functionKey t

/-- The characters of `cs` before the `)` that closes the bracket they stand in,
and those after it; `depth` counts the brackets open among them. -/
def closed (depth : Nat) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == ')' && depth == 0 then some ([], cs) else
      let depth := if c == '[' || c == '(' then depth + 1 else if c == ']' || c == ')' then depth - 1 else depth
      (closed depth cs).map fun (inner, rest) => (c :: inner, rest)

/-- The parameters of a function type, each as the text of one or as the mark `*`
or `/`, where `named` says how those that follow take an argument and `part` gives
the type that a text names. -/
def paramsOfTexts? (part : String → Option Ty) (named : String) :
    List String → Option (List (Option Name × Conv × Ty))
  | [] => some []
  | "*" :: ps => paramsOfTexts? part "* " ps
  | "/" :: ps => paramsOfTexts? part "" ps
  | p :: ps => do
    let (c, p) := match p.splitOn " " with
      | "mut" :: rest@(_ :: _) => (Conv.mutable, " ".intercalate rest)
      | "var" :: rest@(_ :: _) => (.owned, " ".intercalate rest)
      | "imm" :: rest@(_ :: _) => (.read, " ".intercalate rest)
      | _ => (.read, p)
    let (p, default) := match p.splitOn " = " with
      | [p, d] => (p, " = " ++ d)
      | _ => (p, "")
    let named := if ps.contains "/" then "/ " else named
    -- A name stands before the first bracket.
    let (x, t) := match p.splitOn ": " with
      | x :: t@(_ :: _) => if x.contains '(' then (none, p) else (some (named ++ x ++ default), ": ".intercalate t)
      | _ => (none, p)
    let t ← part t
    let rest ← paramsOfTexts? part (if named == "/ " then "" else named) ps
    pure ((x, c, t) :: rest)

/-- The type of a function that the text `s` writes (`functionKey`), if it is
one. `split` gives the parts of a text between its commas, and `part` the type
that such a part names. -/
def functionOfKey? (split : List Char → List String) (part : String → Option Ty) (s : String) : Option Ty := do
  let rest ← s.dropPrefix? "def("
  let (inner, rest) ← closed 0 rest.toString.toList
  let (words, result) := match (String.ofList rest).splitOn " -> " with
    | words :: r@(_ :: _) => (words, " -> ".intercalate r)
    | _ => (String.ofList rest, "None")
  let effect ← match (words.splitOn " ").filter (· != "") with
    | ["thin"] => some Effect.plain
    | ["thin", "raises"] | ["raises", "thin"] => some .mayRaise
    | _ => none
  let part (a : String) : Option Ty := if a == "None" then some .noneType else part a
  let ps ← paramsOfTexts? part "" (if inner.isEmpty then [] else split inner)
  pure (.fn (.ofList ps) (← part result) effect)

end MojoGrimoire.Check
