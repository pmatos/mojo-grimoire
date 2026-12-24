import MojoGrimoire.Parse.Conditionals

/-!
The types of comprehensions where only types are asked (#1826).

A walk that infers statements one by one, and does not make the loops that a
comprehension or `List(e)` stands for (`MojoGrimoire.Parse.BodyScope.comprehend`,
`MojoGrimoire.Parse.BodyScope.gather`), reads each as a hidden variable of its type instead.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The comprehensions in the expressions of the statement `s`, each as the
clauses that it holds, the first in the text first. -/
def Stmt.comprehensions (s : Stmt) : List Expr :=
  (((Stmt.visit (m := StateM (List Expr)) fun
    | .call "$listcomp" [e] => some do
      modify (e :: ·)
      pure (.call noneCall [])
    | _ => none) s).run []).2.reverse

/-- Whether the statement `s` holds a comprehension, or a list made of one
iterable, in its expressions. -/
def Stmt.makesLists (s : Stmt) : Bool :=
  ((Stmt.visit (m := StateM Bool) fun
    | .call "$listcomp" _ | .call "List" [_] | .listInit _ [_] => some do
      set true
      pure (.call noneCall [])
    | _ => none) s).run false |>.2

/-- A hidden variable of the type `t`, added to the types in scope, that
stands for a value of that type. -/
def standIn (t : Ty) : StateM TyEnv Expr := do
  let env ← get
  let x := condMark ++ toString env.vars.length
  set { env with vars := (x, t) :: env.vars }
  return .transfer (.var x)

/-- What stands for the comprehension `e`, or for a list that a loop makes
(`TyEnv.gathers`): a variable of the type that it has where nothing expects
one. -/
def BodyScope.typedStandIn (sc : BodyScope) (e : Expr) : Option (StateM TyEnv Expr) :=
  let gathered (t : Ty) (a : Expr) : Option (StateM TyEnv Expr) := do
    guard (Stmt.comprehensions (.discard a)).isEmpty
    return do
      let env ← get
      if env.gathers sc.prog t a then standIn (.list ((env.gathered? sc.prog a).getD t)) else pure e
  match e with
  | .call "$listcomp" es => some do
    let env ← get
    let (_, st) := (sc.lower .unknown (.call listCompCall es)).run { env }
    standIn ((st.env.lookup (condMark ++ toString env.vars.length)).getD .unknown)
  | .call "List" [a] => gathered .unknown a
  | .listInit t [a] => gathered t a
  | _ => none

end MojoGrimoire.Parse
