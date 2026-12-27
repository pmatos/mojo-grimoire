import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.PointerValid
import MojoGrimoire.Check.Ref

/-!
`ref` bindings to values (#1594, rule 1 of `tests/sweep/transfers/README.md`,
#124).

A `ref` binding given a value, such as the result of a call that returns
a value or a construction, binds a temporary of its own that holds the
value. The binding may change it, and it lives until the binding's last
use, as a `var` binding does. A register-passable value that a function
or an initializer returns has no memory origin, and the binding is
`escapingReference` (`registerValue`); an explicit copy of one, `x.copy()`, a `T(copy=x)` or `T(move=x^)`, a tuple or an `Optional` written out, or the
result of a call that gives it in memory, is held as any other value.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the inferred `e` of type `t`, bound by `ref`, is a value that
the binding holds as a temporary of its own: an explicit copy, or a call
or a method call that returns a value, as one that makes an iterator over a place does. A register-passable value only as
a copy, as a tuple or an `Optional` written out, or as the result of a generic function or of another call that gives it in
memory (`TyEnv.resultInMemory`). A range, a call that
returns a reference and an element taken out of a list are left to the
rules of references, and the name of a type has no temporary. -/
def TyEnv.valueTemporary (prog : Program) (env : TyEnv) (e : Expr) : Option Ty → Bool
  | none | some .unknown => false
  | some t =>
    (rangeType? t).isNone && !isTypeValueTy t && !env.refResult prog e && match e with
    | .copy _ => true
    | .list u _ => walksValues u || !(registerValue prog t || isTemplateTy t || isTemplateTy u)
    | .call f _ =>
      !registerValue prog t || isTupleName f || isOptionalName f || (makerText? f).isSome || (prog.generics.lookup f).isSome || isInstance prog f || env.resultInMemory prog e
    | .method p m _ =>
      if registerValue prog t then env.resultInMemory prog e else !(storageMethod m && (env.placeTy prog p matches some (.list _)))
    | _ => false

end MojoGrimoire.Parse
