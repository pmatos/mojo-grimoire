import MojoGrimoire.Parse.Callees
import MojoGrimoire.Parse.SystemSource

/-!
What the library's functions on paths take (#2048): a `Path`, a text, or a value
of a struct of the program that conforms to the trait `PathLike`, whose method
`__fspath__` gives the text. The rule is in `tests/sweep/paths/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core
open MojoGrimoire.Check

/-- The call that the call `f(args)` of a library's function on paths is. If one
of the arguments is a struct of the program that conforms to `PathLike`, each struct
gives the text that its `__fspath__` returns, and the form of `f` that takes texts (`textForm`)
runs. That form also runs if one of the arguments is a place that holds a `String`
and none is a path. -/
def pathCall (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Name × List Expr :=
  if (funNamed prog (textForm f)).isNone || (env.lookup f).isSome then (f, args) else
  let kinds := args.map fun a =>
    let (x, e) := splitKeyword a
    (x, e, (inferExpr prog env .unknown e).2)
  let place := kinds.any fun (_, e, t) => t == some .string && e matches .place _
  let path := kinds.any fun (_, _, t) => t matches some (.struct _)
  let own := kinds.any fun (_, _, t) => t != some (.struct "Path") && (t matches some (.struct _)) && t.any (conformsTo prog · "PathLike")
  if own then
    (textForm f, kinds.map fun (x, e, t) =>
      let text := if (declaredMethod prog t "__fspath__").isNone then e else
        match t with
        | some (.struct s) => .call (methodCallee s "__fspath__") [e]
        | _ => e
      x.elim text (keywordArg · text))
  else if place && !path then (textForm f, args) else (f, args)

/-- The value of `p.__fspath__()` for a place `p` that holds a text, or a view of
one, of the type `t`: the text as a `String`. -/
def textPath? (t : Option Ty) (p : Place) (m : Name) (args : List Expr) : Option Expr :=
  if m == "__fspath__" && args.isEmpty && (textTy t || viewsText t) then some (.call "String" [.place p]) else none

end MojoGrimoire.Parse
