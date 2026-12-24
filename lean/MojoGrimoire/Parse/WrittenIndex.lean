import MojoGrimoire.Parse.Expr

/-!
An index that stands where a type argument is expected, read from the text that
the annotation keeps.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Keep the enclosing type of a `Self` operand separate from the
source spelling. Replacing it by a bare name would let a local hide
that type. The separator cannot occur in a source name or index, and
prevents tagging the same expression twice. -/
def indexWithSelf (owner s : Name) : Name :=
  if s.contains 'S' && indexSpelling s &&
      (lex s).toOption.any (fun ts => ts.any (·.tok == .ident "Self")) then
    s ++ "$" ++ owner
  else s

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
