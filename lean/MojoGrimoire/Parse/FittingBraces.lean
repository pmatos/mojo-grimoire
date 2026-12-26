import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.OverloadCalls

/-!
Braces as an argument that no initializer takes (#1917).

`f({1, 2})` makes a value of the parameter's struct from what the braces hold. When no
initializer of the struct takes it, the argument does not fit.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The creation `e` that braces stand for as an argument: a fault of the argument when no initializer takes what
they hold (#1917). -/
def fittingBraces (prog : Program) (env : TyEnv) : Expr → Expr
  | e@(.call f args) =>
    let fits := match callSig prog f with
      | .ok sig => sig.params.length == args.length && (args.zip sig.params).all fun (a, p) => takes a p
      | .error _ => (caseFault? f).isSome
    if fits then e else .call (CaseFault.unfit f).callee args
  | e => e
where
  /-- Whether the parameter `p` takes `a`, if inference knows the type of `a`. -/
  takes (a : Expr) (p : Param) : Bool := match env.leafTy prog a with
    | none => true
    | t => a matches .place _ || (argConversions (env.resArg prog a t) p).isSome

end MojoGrimoire.Parse
