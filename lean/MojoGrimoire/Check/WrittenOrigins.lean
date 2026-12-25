import MojoGrimoire.Check.Env
import MojoGrimoire.Check.PreludeNames

/-!
The errors of what a program writes in the place of an origin (#1822). Each argument for an origin parameter
is an origin, and each argument of `origin_of` a place. An index in one is a number, and is checked but never runs.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the name `x`, written where an origin is expected, names what has no place: a literal
(`MojoGrimoire.Parse.literalOrigin?`), or a type or a function of the program or of the library. -/
def namesNoPlace (prog : Program) (x : Name) : Bool :=
  !Name.isIdentifier x || ["True", "False", "None"].contains x || preludeNames.contains x ||
    (findStruct prog x).isSome || (findFun prog x).isSome

/-- The type of what `path` leads to in an index in an origin, `i` or `a.i`, where `look` gives the types of the
variables. A literal text or the name of a type is no index. -/
def indexPathType (prog : Program) (look : Name → Option Ty) : List Name → Except CheckError Ty
  | [] => throw (.noMatchingMethod "__getitem__")
  | x :: fields => match look x with
    | none => throw (if namesNoPlace prog x then .noMatchingMethod "__getitem__" else .unknownVariable x)
    | some t => fields.foldlM (fieldOf prog) t

/-- The type of an element that a number leads to in a value of type `t`. -/
def countedElem : Ty → Except CheckError Ty
  | .num t => pure (.num t)
  | .list t | .array t _ | .listIter t (.view _) | .listIter t (.held ..) => pure t
  | _ => throw (.noMatchingMethod "__getitem__")

/-- The error of the index with the parts `parts` in an origin, `xs[i]` or `xs[a.i + f(j)]`: a name that is unknown,
a field that is missing, or a value that is no number where the index needs one. -/
def indexError (prog : Program) (look : Name → Option Ty) (parts : List IndexPart) : Option CheckError :=
  let number (t : Ty) : Except CheckError Unit := unless t.isNum do throw (.noMatchingMethod "__getitem__")
  parts.findSome? fun part =>
    let checked : Except CheckError Unit := match part with
      | .value path => do number (← indexPathType prog look path)
      | .element path => do number (← countedElem (← indexPathType prog look path))
      | .result f => match findFun prog f with
        | some fd => number fd.result
        | none => throw (.unknownVariable f)
      | .mention path => do let _ ← indexPathType prog look path
    match checked with
    | .ok _ => none
    | .error e => some e

/-- The error of the name `x`, which no variable in scope has, where an origin is expected: `V[x]`, or, where
`placed` holds, `origin_of(x)`. -/
def noOriginError (prog : Program) (placed : Bool) (x : Name) : CheckError :=
  if !namesNoPlace prog x then .unknownVariable x else if placed then .escapingReference x else .typeMismatch .unknown .unknown

end MojoGrimoire.Check
