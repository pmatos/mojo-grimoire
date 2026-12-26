import MojoGrimoire.Core.Library
import MojoGrimoire.Parse.Layout

/-!
`...` as a value (#1600): the only value of a type of its own that has no
members and no operators, and that no other type takes.

As a statement `...` does nothing, and in the brackets after a name it leaves
the arguments of a type open. Everywhere else it is a value, for which a call
of the constructor of a hidden struct stands.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The hidden struct whose only value is `...`, with a name that no program can write. -/
def ellipsisType : Name := appliedName "Ellipsis" []

/-- The declaration of `ellipsisType`, in a text of the library. -/
def ellipsisSource : String := "
@fieldwise_init
struct Ellipsis(TrivialRegisterPassable):
    pass
"

/-- Whether `...` is a value after the token `before`, inside brackets of which
the innermost is `inner`: `some true` for those after a name or another operand. -/
def ellipsisIsValue (before : Tok) (inner : Option Bool) : Bool :=
  match inner, before with
  | some applied, _ => !applied
  | none, .newline | none, .dedent | none, .indent _ | none, .sym ":" | none, .sym ";" => false
  | none, .ident "from" | none, .ident "import" | none, .sym "." | none, .sym "..." => false
  | none, _ => true

/-- The tokens `ts` with a call of the constructor of `ellipsisType` in the place of
each `...` that is a value, after the token `before` and inside the brackets `open_`. -/
def ellipsisCalls (before : Tok) (open_ : List Bool) : List Token → List Token
  | [] => []
  | t :: ts =>
    let inner := match t.tok with
      | .sym "[" => endsOperand before :: open_
      | .sym "(" | .sym "{" => false :: open_
      | .sym "]" | .sym ")" | .sym "}" => open_.tail
      | _ => open_
    let rest := ellipsisCalls t.tok inner ts
    if t.tok == .sym "..." && ellipsisIsValue before open_.head? then
      [Tok.ident ellipsisType, .sym "(", .sym ")"].map (⟨·, t.line⟩) ++ rest
    else t :: rest

/-- The tokens `ts` with `ellipsisCalls`, which only a text with a `...` needs. -/
def withEllipsisValues (ts : List Token) : List Token :=
  if ts.any (·.tok == .sym "...") then ellipsisCalls .newline [] ts else ts

/-- Whether a `...` among the tokens `ts` is a value. -/
def hasEllipsisValue (ts : List Token) : Bool :=
  (withEllipsisValues ts).any (·.tok == .ident ellipsisType)

end MojoGrimoire.Parse
