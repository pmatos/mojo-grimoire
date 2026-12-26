import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.TemplateParts
import MojoGrimoire.Parse.TemplateTypes

/-!
A t-string that a list, a tuple or an optional value holds, or that a function takes (#1820).

`(t"a{x}", 2)` holds a value with a pointer to `x`: a later change of `x` shows
when the tuple is printed, and what ends a reference to `x` ends the tuple. What a hole
makes, as in `t"{f()}"`, the value owns.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The field for the part `e` of a t-string, with its type: a pointer to a place, which only reads it, and any
other value as it is. A view of a text is the text that it shows now, since no later change ends the t-string or
shows in it. A `read` parameter of a type like `Int` is no place that a pointer can show. -/
def TyEnv.templatePiece (prog : Program) (env : TyEnv) (e : Expr) : Expr × Option Ty :=
  let t := (exprTyAt prog env.located e).map fun
    | .str _ => .string
    | t => t
  let pointer (e : Expr) :=
    env.settle prog (.list (.listIter .unknown (.pointer .reading .open)) [pointerMade e],
      some (.listIter .unknown (.pointer .reading .open)))
  if e matches .str _ | .int _ | .num _ | .bool _ then (e, t) else
  -- What `TyEnv.holeValue` found wrong is no value.
  if e matches .list (.struct _) [] then (e, none) else
  if t.any (fun t => isTextSpan t || isHeldText t) then (.call "String" [e], some .string) else
  if t.any isView then env.heldElement prog (e, t) else
  match e with
  | .place p | .transfer p | .copy p =>
    let x := (MojoGrimoire.Check.splitPlace p).1
    -- A name for no value, such as that of a type or a function, is wrong as it is.
    if !x.startsWith "$" && (env.lookup x).isNone && !env.localRefs.contains x then (e, t) else
    if t.any (byValueIn prog) && env.fixed.contains x && !env.localRefs.contains x then (e, t)
    else pointer (.place p)
  | _ => pointer e

/-- The field for the part `e` of a t-string (`TyEnv.templatePiece`), once its type is known. -/
def TyEnv.knownPiece? (prog : Program) (env : TyEnv) (e : Expr) : Option (Expr × Ty) :=
  let (e, t) := env.templatePiece prog e
  match t with
  | none | some .unknown | some (.listIter .unknown _) | some (.listIter _ (.pointer _ .open)) => none
  | some t => some (e, t)

/-- Whether `e` names a method of a value without calling it. -/
def TyEnv.uncalledMethod (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  isMethodRef e || (methodName? e).any fun (p, m) => (env.placeTy prog p).any fun t => (boundMethod? prog t m).isSome

/-- The t-string that the call `f` of a t-string as a value makes, with its inferred argument `args`: a value of
a type of its own (`templateTy`), once the type of each part is known. A part that never has one is an error, that
of the part itself when it is a method that nothing calls. -/
def TyEnv.templateMade (prog : Program) (env : TyEnv) (f : Name) (args : List (Expr × Option Ty)) : Expr × Option Ty :=
  let parts := match args with
    | [(.call "String" parts, _)] => some (splitLayout parts).2
    | _ => none
  match parts.bind (·.mapM (env.knownPiece? prog)) with
  | some pieces =>
    let t := templateTy (templateIndex f) (pieces.map (·.2))
    (construction t (pieces.map (·.1)), some t)
  | none =>
    match (parts.getD []).find? fun e => (env.knownPiece? prog e).isNone with
    | some e => if env.uncalledMethod prog e then (.call "String" [e], none) else (.call (noMatchName f) (args.map (·.1)), none)
    | none => (.call (noMatchName f) (args.map (·.1)), none)

end MojoGrimoire.Parse
