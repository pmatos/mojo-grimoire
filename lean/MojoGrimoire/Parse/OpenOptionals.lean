import MojoGrimoire.Parse.Iterators

/-!
Loops over an optional value of a type parameter (#1825).

A loop over an optional value `d` walks a copy of it, so the type that it holds has to be
one that can be copied. Generic code is accepted without that, `for x in d` with a
`d: Optional[T]` of any `T`: only a call with a type that cannot be copied is an error. In the body
`x` refers to the value, so `T` need not be `Deinitable` either
(`tests/sweep/associated-types/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type parameter whose value `t` holds, if `t` is an optional value of one that lacks
`Copyable` or `Deinitable`. -/
def openHeld? (prog : Program) (t : Ty) : Option Ty := do
  guard (isOptionalTy t)
  let u ← heldTy? prog t
  let .struct a := u | none
  guard ((findStruct prog a).any (·.archetype))
  guard (!(copyingOf prog u != .none && conformsTo prog u "Deinitable"))
  pure u

/-- The loop over the optional value `source` of the type `t`, whose type parameter `u`
(`openHeld?`) names the element `x`. One that gives its value up needs a `T` that can be moved and
destroyed. -/
def TyEnv.openLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t u : Ty) (b : LoopBinding) : ForLoop :=
  let root := "$optional" ++ toString env.vars.length
  let given := source matches .transfer _
  let outer := env.push root t
  let setup := if source matches .place _ || env.refResult prog source then Stmt.refDecl root source else .decl root t (some source)
  let lacking := given && !["Movable", "Deinitable"].all (conformsTo prog u)
  let setup := if lacking then [.expr (.call (unmetCallee true "__iter__") [source])] else [setup]
  let next := if x == "_" then [] else [Stmt.refDecl x (.place (.field (.var root) heldField))]
  let inner := if x == "_" then outer else
    { outer.push x u with fixed := if b == .ref then outer.fixed else x :: outer.fixed, localRefs := x :: outer.localRefs }
  ⟨setup, .method (.var root) "__bool__" [], next, inner, outer⟩

end MojoGrimoire.Parse
