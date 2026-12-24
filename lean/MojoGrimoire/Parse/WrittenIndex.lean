import MojoGrimoire.Parse.Expr

/-!
An index that stands where a type argument is expected, read from the text that
the annotation keeps.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Read the saved subscript and recover the type denoted by `Self`
if present. A bare `List` or `Array` in a scalar expression can only
denote a local. -/
def writtenIndex : Ty → Option (Expr × Option Name)
  | .struct s => do
    guard (!s.startsWith "$")
    let (s, owner) ← if s.contains '$' then
        match s.splitOn "$" with
        | [body, owner] => if Core.Name.isStructName owner then some (body, some owner) else none
        | _ => none
      else some (s, none)
    guard (indexSpelling s)
    let toks ← (lex s).toOption
    let (e, rest) ← ((arith (10 * toks.length + 100) [addOps, mulOps]).run
      { toks, lines := [], bodies := [], locals := ["List", "Array"] }).toOption
    guard (rest.toks.all (·.tok == .newline) && scalarIndex e)
    pure (e, owner)
  | _ => none

end MojoGrimoire.Parse
