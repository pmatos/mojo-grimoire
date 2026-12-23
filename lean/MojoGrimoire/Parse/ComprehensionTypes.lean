import MojoGrimoire.Parse.Conditionals

/-!
The types of comprehensions where only types are asked (#1826).

A walk that infers statements one by one, and does not make the loops that a
comprehension stands for (`MojoGrimoire.Parse.BodyScope.comprehend`), reads
each as a hidden variable of its type instead.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What stands for the comprehension `e`: a variable of the type that it has
where nothing expects one, added to the types in scope. -/
def BodyScope.typedStandIn (sc : BodyScope) : Expr → Option (StateM TyEnv Expr)
  | .call "$listcomp" es => some do
    let env ← get
    let (_, st) := (sc.lower .unknown (.call listCompCall es)).run { env }
    let x := condMark ++ toString env.vars.length
    let t := (st.env.lookup x).getD .unknown
    set { env with vars := (x, t) :: env.vars }
    return .transfer (.var x)
  | _ => none

/-- The comprehensions in the expressions of the statement `s`, each as the
clauses that it holds, the first in the text first. -/
def Stmt.comprehensions (s : Stmt) : List Expr :=
  (((Stmt.visit (m := StateM (List Expr)) fun
    | .call "$listcomp" [e] => some do
      modify (e :: ·)
      pure (.call noneCall [])
    | _ => none) s).run []).2.reverse

end MojoGrimoire.Parse
