import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Check.Generics

/-!
The types that the arguments of a call of a generic function give its type
parameters (#1333).

A list literal has no type of its own: `[1, 2]` is a list where a list is
expected and an array elsewhere. Passed to a parameter `List[T]`, it gives
`T` the type of its elements (`literalTy`), before the call knows which list
it is to be.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the argument `e`, inferred as `t`, for a parameter of the type
`p`: a list literal with no type of its own is a list or an array as `p` is
one, of the type that its elements merge to, or, when they are literals too,
of what the first is for the elements of `p`. -/
def TyEnv.literalTy (prog : Program) (env : TyEnv) : Ty → Expr → Option Ty → Option Ty
  | .list p, .list .unknown (e :: _), t => .list <$> env.literalTy prog p e (element e t)
  | .array p _, .list .unknown es@(e :: _), t =>
    (.array · es.length) <$> env.literalTy prog p e (element e t)
  | _, _, t => t
where
  /-- The type of the first element `e` of a literal of the type `t`. -/
  element (e : Expr) : Option Ty → Option Ty
    | some (.array u _) => some u
    | _ => env.leafTy prog e

/-- The instance that a call of the generic function `g` runs with the typed
arguments `args` and then the default values `pad` (`genericCall`), where a
list literal counts as its parameter's type has it (`TyEnv.literalTy`), and a member with no type before it
has the type of another argument whose parameter has the same type, as braces with names
have that of an argument before them. -/
def TyEnv.genericCall (prog : Program) (env : TyEnv) (g : Name) (args : List (Expr × Option Ty))
    (pad : List Expr := []) : Option (Name × List Param × Ty) :=
  let h := ((inferredCallee prog g).map (·.1)).getD g
  let ps := ((genericDecl prog h).elim [] (genericParams h)).map (·.ty)
  let ts := (args.zipIdx).map fun ((e, t), i) => (ps[i]?).elim t fun p => env.literalTy prog p e t
  let ts := (args.zip ts).zipIdx.map fun (((e, _), t), i) => if !startsExpected e && !isUntypedBraces e then t else
    (ps.zip (if isUntypedBraces e then ts.take i else ts)).findSome? fun (p, u) => if ps[i]? == some p then u else none
  Check.genericCall prog g (ts ++ pad.map fun _ => none)

end MojoGrimoire.Parse
