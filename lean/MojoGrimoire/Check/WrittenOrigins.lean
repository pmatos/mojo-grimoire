import MojoGrimoire.Check.Env
import MojoGrimoire.Check.PreludeNames

/-!
The errors of what a program writes in the place of an origin (#1822). Each argument for an origin parameter
is an origin, and each argument of `origin_of` a place. An index in one is checked as the argument of a subscript is,
but never runs.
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

/-- What a subscript in an origin, `x[i]`, needs as the index of a value of type `t`, and what it leads to: a list
takes any number (`none`), and a struct what its method `__getitem__` takes, which has to return a reference. -/
def subscripted (prog : Program) (t : Ty) : Except CheckError (Option Ty × Ty) :=
  match t with
  | .struct s =>
    if !(findStruct prog s).any (·.methods.any (·.name == "__getitem__")) then throw (.notAList t) else do
      let sig ← methodSig prog t "__getitem__" 1
      if sig.origin.isNone then throw (.escapingReference "__getitem__")
      pure (sig.params.head?.map (·.ty), sig.result)
  | .num _ | .bool => throw (.escapingReference "__getitem__")
  | .listIter u _ => pure (none, u)
  | .unknown => pure (none, .unknown)
  | _ => return (none, ← countedElem t)

/-- The error of the index with the parts `parts` in an origin, `xs[i]` or `xs[a.i + f(j)]`: a name that is unknown,
a field that is missing, or a value that does not fit where the index needs one of the type `needed`, or any number. An
index without parts is a literal number. -/
def indexError (prog : Program) (look : Name → Option Ty) (parts : List IndexPart) (needed : Option Ty := none) :
    Option CheckError :=
  let misfit (t : Ty) : CheckError := needed.elim (.noMatchingMethod "__getitem__") (.typeMismatch · t)
  let fits (t : Ty) : Except CheckError Unit := unless needed.elim t.isNum (· == t) do throw (misfit t)
  if parts.isEmpty then (if needed.all Ty.isNum then none else some (misfit .int)) else
  parts.findSome? fun part =>
    let checked : Except CheckError Unit := match part with
      | .value ["\"\""] => fits .string
      | .value path => do fits (← indexPathType prog look path)
      | .element path => do fits (← countedElem (← indexPathType prog look path))
      | .result f => match findFun prog f with
        | some fd => fits fd.result
        | none => throw (.unknownVariable f)
      | .mention path => if path.all Name.isIdentifier then discard (indexPathType prog look path) else pure ()
    match checked with
    | .ok _ => none
    | .error e => some e

/-- The error of a subscript in the steps `steps` of an origin that start at a value of type `t`, if that is known
(`subscripted`, `indexError`). -/
def subscriptError (prog : Program) (look : Name → Option Ty) : Option Ty → List OriginStep → Option CheckError
  | _, [] => none
  | t, s :: steps =>
    let index (parts : List IndexPart) : Option CheckError := match t.map (subscripted prog) with
      | some (.error e) => some e
      | some (.ok (needed, u)) => (indexError prog look parts needed).or (subscriptError prog look (some u) steps)
      | none => (indexError prog look parts).or (subscriptError prog look none steps)
    match s with
    | .index => index []
    | .indexBy parts => index parts
    | .field f => subscriptError prog look (t.bind fun t => (fieldOf prog t f).toOption) steps
    | .mut _ => subscriptError prog look t steps
    | .element => subscriptError prog look (t.bind fun t => (countedElem t).toOption) steps
    | .pointee | .origin => subscriptError prog look none steps

/-- The error of the name `x`, which no variable in scope has, where an origin is expected: `V[x]`, or, where
`placed` holds, `origin_of(x)`. -/
def noOriginError (prog : Program) (placed : Bool) (x : Name) : CheckError :=
  if !namesNoPlace prog x then .unknownVariable x else if placed then .escapingReference x else .typeMismatch .unknown .unknown

end MojoGrimoire.Check
