import MojoGrimoire.Parse.Conditionals

/-!
A comprehension that a statement gives to a place (#1826).

`p = [e for x in xs]`, `var p = [e for x in xs]` and `ref p = [e for x in xs]` make no
value of their own. The place first becomes empty, and then the loops
of the comprehension fill it. So what `p` held is gone when the first
iterable is evaluated, and `xs = [x for x in xs]` leaves `xs` empty.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A comprehension that fills a place: its clauses, its type and its value before
the first round. -/
structure Filling where
  clauses : Expr
  ty : Ty
  start : Expr

/-- How the expression `e` fills a place where `exp` is expected, if it is a
comprehension whose type has the method that takes the elements. A type without its
parameters has none (`bareComprehension`), nor has a list of views whose type does not
name what they show (`TyEnv.heldElement`). -/
def BodyScope.filling? (sc : BodyScope) (exp : Ty) : Expr → LowerM (Option Filling)
  | .call "$comp" [e] => do
    if isBareType sc.prog exp then return none
    let m := compMethod e
    let some t ← (if exp != .unknown then pure (some exp) else
        dryRun (sc.comprehend (fun es => do pure (compType? sc.prog (sc.elementTy (← get).env) m es)) e))
      | return none
    if t == .list textSpan || !fills sc.prog t m (if m == "__setitem__" then 2 else 1) then return none
    pure ((emptyValue t).map fun start => ⟨e, t, start⟩)
  | _ => pure none

/-- Runs the loops of the comprehension `f`, which put their elements into `p`. -/
def BodyScope.fill (sc : BodyScope) (p : Place) (f : Filling) : LowerM Unit := do
  let _ ← sc.comprehend (fun es => do sc.emit (.expr (.method p (compMethod f.clauses) (compValues es))); pure none) f.clauses

end MojoGrimoire.Parse
