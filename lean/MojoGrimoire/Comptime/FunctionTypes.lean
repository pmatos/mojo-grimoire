import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.FunctionTraits

/-!
The types of functions where a type is read at compile time, with the type of the
errors that they raise (#1918).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The error of the trait `t` of the function type `u` (`traitType?`) where a type is
needed. What is wrong with a type in it, such as a name that nothing declares, is the first error. -/
def refuseTrait {α : Type} (r : Reader) (sc : Scope) (t u : Ty) : M α := do
  -- Reading the type declares the copies of the structs that it names.
  let u ← r.ty sc u
  let st ← get
  let unknown (s : Name) := unknownIn st (.struct ((nameParts s).elim s (·.1)))
  let own := (Parse.Ty.structNames u).findSome? fun s => st.marks.lookup s <|> (unknown s).map .unknownVariable
  let twice := match u with
    | .fn ps .. => (repeatedParam [] ps).map CheckError.duplicate
    | _ => none
  -- `own` finds each name that is unknown: the type of a vector is none of them.
  -- `NoneType` has a name that only the model gives it.
  let other := (annotationError st.out (Ty.substStructs [(noneTypeName, .noneType)] u)).filter fun e => !(e matches .unknownVariable _)
  reject sc ((own <|> twice <|> other).getD (.typeMismatch t .unknown))

/-- The parameters `ps` of a function type with one for each type that `*Ts` stands for in the place of
`*a: *Ts` (`packTy`). -/
def withoutPacks (r : Reader) (sc : Scope) (ps : List (Option Name × Conv × Ty)) : M (List (Option Name × Conv × Ty)) :=
  ps.flatMapM fun (x, c, t) => do
    let some types := packTyName? t | return [(x, c, t)]
    match ← r.known sc (.var types) with
    | some (.types _ ts _) => pure (ts.zipIdx.map fun (t, i) => (some (typedSlot i ++ (typeFormal x).name), c, t))
    | some _ => reject sc (.invalidType t)
    | none => reject sc (.unknownVariable types)

/-- The type of a function that takes `ps`, gives a `u` and raises a `raised`, if that
is given and is no `Error`. -/
def functionTy (r : Reader) (sc : Scope) (raised : Option Ty) (ps : List (Option Name × Conv × Ty)) (u : Ty)
    (effect : Effect) : M Ty := do
  let ps := (raised.filter (· != errorType)).elim (FnParams.ofList ps) (FnParams.ofList ps).raising
  pure (.fn ps (← r.ty sc u) effect)

end MojoGrimoire.Comptime
