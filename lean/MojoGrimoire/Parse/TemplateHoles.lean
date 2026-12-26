import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Core.TextTemplate
import MojoGrimoire.Parse.Hoist

/-!
The values that a t-string that is a value refers to when no variable holds them (#1820).

`(t"{f()}", 2)` refers to what `f()` gives, which lives until the last use of
the tuple, as a hidden variable declared before the statement would. So it is made in one, like a value
that a pointer from a call points to (`TyEnv.pointedValues`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the part `e` of a t-string is a value that no variable holds, which the t-string refers to: no literal,
no place and no reference, nor a view, which is kept as what it shows. -/
def TyEnv.madeHole (prog : Program) (env : TyEnv) : Expr → Bool
  | .str _ | .int _ | .num _ | .bool _ | .funRef _ | .transfer _ | .copy _ => false
  | .place p => env.madePlace prog p
  | e => let (e, t) := inferExpr prog env .unknown e
    !env.refResult prog e && !t.any isView

/-- For each part of the t-string `e` that is a value, a parameter that refers to it when no variable
holds it. None when `e` is no such t-string or refers to places alone. -/
def TyEnv.madeHoles (prog : Program) (env : TyEnv) : Expr → List (Option Param)
  | .call f [.call "String" parts] =>
    if !isTemplateName f then [] else
    let made := parts.map fun e => if env.madeHole prog e then some ⟨.read, "hole", .unknown⟩ else none
    if made.any Option.isSome then made else []
  | _ => []

/-- The t-string `e` with the values that no variable holds in hidden ones, and what is left of them evaluated now. -/
def BodyScope.keepHoles (sc : BodyScope) (e : Expr) : LowerM Expr := do
  let made := (← get).env.madeHoles sc.prog e
  match e with
  | .call f [.call g parts] => if made.isEmpty then pure e else pure (.call f [.call g (← sc.keepValues made parts)])
  | e => pure e

end MojoGrimoire.Parse
