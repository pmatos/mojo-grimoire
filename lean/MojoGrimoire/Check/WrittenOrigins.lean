import MojoGrimoire.Check.Env
import MojoGrimoire.Check.PreludeNames

/-!
The errors of what a program writes in the place of an origin (#1822). Each argument for an origin parameter
is an origin, and each argument of `origin_of` a place. An index in one is a number.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of the index `path` in an origin, `xs[i]` or `xs[a.i]`, where `look` gives the types of the variables: one
that is unknown, a field that is missing, or a value that is no index. -/
def indexError (prog : Program) (look : Name → Option Ty) : List Name → Option CheckError
  | [] => none
  | x :: fields => match look x with
    | none => some (.unknownVariable x)
    | some t => match fields.foldlM (fieldOf prog) t with
      | .ok u => if u.isNum then none else some (.noMatchingMethod "__getitem__")
      | .error e => some e

/-- Whether the name `x`, written where an origin is expected, names what has no place: a literal
(`MojoGrimoire.Parse.literalOrigin?`), or a type or a function of the program or of the library. -/
def namesNoPlace (prog : Program) (x : Name) : Bool :=
  !Name.isIdentifier x || ["True", "False", "None"].contains x || preludeNames.contains x ||
    (findStruct prog x).isSome || (findFun prog x).isSome

/-- The error of the name `x`, which no variable in scope has, where an origin is expected: `V[x]`, or, where
`placed` holds, `origin_of(x)`. -/
def noOriginError (prog : Program) (placed : Bool) (x : Name) : CheckError :=
  if !namesNoPlace prog x then .unknownVariable x else if placed then .escapingReference x else .typeMismatch .unknown .unknown

end MojoGrimoire.Check
