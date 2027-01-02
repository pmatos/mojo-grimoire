import MojoGrimoire.Parse.ConditionalTypes
import MojoGrimoire.Parse.Counters
import MojoGrimoire.Parse.HiddenTypes
import MojoGrimoire.Parse.LateLiterals

/-!
The form that inference gives a literal, apart from how its elements are
inferred: `MojoGrimoire.Parse.ownForms` infers them once for every type that
may be expected of the literal, and for the form that `len` takes, so that a
chain of nested calls is inferred in time linear in its depth (#335, #2474).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The literal of the elements `es`, written with the type `t`, where the type
`exp` is expected. `infer` gives the elements for the types expected of them,
and `passed` for the parameters of an initializer. -/
def TyEnv.literalForm (prog : Program) (env : TyEnv) (t exp : Ty) (es : List Expr)
    (infer : List Ty → List (Expr × Option Ty)) (passed : List Param → List Expr) : Expr × Option Ty :=
  let t := if t == .unknown && isSequenceTy exp then exp else resolveOrigins prog env.located (env.collectionType prog true t)
  if let some r := libraryCreation? prog env t es.length infer <|> appliedCreation prog t es.length infer passed <|>
    functionList? prog t exp es infer then r else
  literalResult t exp (fun u => (mergedValues prog u (infer (List.replicate es.length u))).map (env.heldTexts prog))

end MojoGrimoire.Parse
