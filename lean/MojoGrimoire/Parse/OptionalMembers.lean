import MojoGrimoire.Parse.TupleMembers

/-!
`o.map(f)` (#1332): what the function `f` gives for the value in the optional
value `o`, as an optional value of its own, and an empty one where `o` is empty.

The method takes `o`, so an `o` that a variable holds is copied implicitly or
given away (`o^.map(f)`), and `f` gets the value itself. `f` takes one value of
the type that `o` holds, and may not raise. Each type of `o` and of `f` has a
function of its own.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call of the method `m` of the optional value `p` of the type `t` with the
arguments `typed`, looked at only when it is `map`. -/
def optionalCall? (prog : Program) (p : Place) (t : Ty) (m : Name) (typed : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (m == "map" && isOptionalTy t)
  let .list u ← (findStruct prog (typeName t)).bind (·.fields.lookup heldField) | none
  let args := typed.get
  match args with
  | [] => some (.call (misboundCallee (.missing "mapper")) [], none)
  | _ :: _ :: _ => some (.call (misboundCallee .extra) (args.map (·.1)), none)
  | [(g, some h)] =>
    -- What is no such function fits no mapper.
    let misfit : Expr × Option Ty := (.list (.list (literalTy 0)) [], none)
    match h with
    | .fn (.cons _ _ w .nil) v false => if w != u then some misfit else
      let result := optionalOf v
      some (.call (functionName "optionalMapped" ([t, result, h].map Print.tyText)) [takenReceiver p, g], some result)
    | .unknown => none
    | _ => some misfit
  | _ => none

end MojoGrimoire.Parse
