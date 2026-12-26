import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.OpenOptionals

/-!
Loops over the iterators that a variable holds (#1825).

A loop walks a copy of the iterator, or the iterator itself after `^`. One over
a list, an array or a view gives references to the elements, and does not ask
whether the list has changed. Any other is a loop as over an iterator of the
program (`MojoGrimoire.Parse.TyEnv.ownLoop?`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The iterator that `e` makes as the head of a loop, inferred, with what it
walks written out (`TyEnv.iteratorCall`), `fuel` iterators deep at most. -/
def TyEnv.walkedExpr (prog : Program) (env : TyEnv) : Nat → Expr → Expr × Option Ty
  | 0, e => inferExpr prog env .unknown e
  | fuel + 1, e => match e with
    | .call "$turned" [e, _] => env.walkedExpr prog fuel e
    | .call f args =>
      let g := (givenNames f).2
      if (env.lookup f).isNone && ("reversed" :: iteratorFunctions ++ iterationFunctions).contains g && libraryNames prog g then
        (env.functionCall prog f (Thunk.mk fun _ => walkedArgs prog f (args.map (env.walkedExpr prog fuel)) true) true).getD
          (inferExpr prog env .unknown e)
      else inferExpr prog env .unknown e
    | e => inferExpr prog env .unknown e

/-- Whether the iterator that a loop over `e` walks holds one that a variable
could hold, or walks what is no list, array, range or view. -/
def walksValue (prog : Program) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, .call _ args => args.any fun
    | .callValue t a [] => isIteratorTy t || (collectionElem? prog t).isSome || walksValue prog fuel a
    | _ => false
  | _, _ => false

/-- What a loop over `e` walks, with its type: the iterables below the calls of
iterator functions, unless one of them is an iterator that a variable holds, or
the steps of the loop do not have the call (`TyEnv.steps`). -/
def TyEnv.walkedSource (prog : Program) (env : TyEnv) (e : Expr) : Expr × Option Ty :=
  let r := env.walkedExpr prog 64 e
  let valued := walksValue prog 64 r.1 || match r with
    | (.call f _, some t) => (iteratorCallee? f).isSome && (env.steps prog 64 [] r.1 t).isNone
    | _ => false
  if valued then inferExpr prog env .unknown e else r

/-- What a loop over `e` asks for its iterator: `e`, but `iter(e)` for an optional
value, unless that is one of a type parameter (`openHeld?`). -/
def TyEnv.askedSource (prog : Program) (env : TyEnv) (e : Expr) : Expr :=
  if (inferExpr prog env .unknown e).2.any fun t => isOptionalTy t && (openHeld? prog t).isNone then .call iterCall [e] else e

/-- The loop over the iterator `source` of the type `t`, when it gives references
to the elements, each with the name `x` as `b` says. -/
def TyEnv.referenceLoop? (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty) (b : LoopBinding) :
    Option ForLoop := do
  guard (givesReferences t)
  let elem ← iteratorElem? prog t
  let suffix := toString env.vars.length
  let it := "$walk" ++ suffix
  let outer := env.push it t
  let show' := Expr.method (.var it) (if b == .ref then "$show" else "$read") []
  let free := (originsIn t).all (·.1 != .reading)
  let next := if x == "_" then Stmt.discard show'
    else if b == .var then .decl x elem (some (.method (.var it) "$take" []))
    else .refDecl x show'
  let fixed := if b == .ref && free then outer.fixed else x :: outer.fixed
  let inner := if x == "_" then outer else if b == .var then outer.push x elem else
    { outer.push x elem with fixed, localRefs := x :: outer.localRefs }
  pure ⟨[.decl it t (some source)], .method (.var it) "$more" [], [next], inner, outer⟩

end MojoGrimoire.Parse
