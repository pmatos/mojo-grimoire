import MojoGrimoire.Core.Decorator
import MojoGrimoire.Core.Syntax
import MojoGrimoire.Parse.Operators

/-!
The bodies that do not fit the decorators of their function, as they are written
(#1819): that of an `@unavailable` function is `...`, and
`@always_inline("builtin")` excludes some forms.

The rest of the check of the second comes once the types are known
(`MojoGrimoire.Check.checkEvaluated`). By then a conditional expression is an `if`, an
augmented assignment is an assignment, `3` may be a number of any type, and a constant
may stand as `_ = e`, so these forms are found here, in the body as written.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the expression `e` has a literal of a `Float64` or an augmented
assignment. -/
def beyondExpr : Expr → Bool
  | .num (.literal _) => true
  | .unary _ a => beyondExpr a
  | .binary _ a b => beyondExpr a || beyondExpr b
  | .call f es => augOps.any (augCallee ·.2 == f) || es.attach.any fun ⟨e, _⟩ => beyondExpr e
  | .method _ _ es => es.attach.any fun ⟨e, _⟩ => beyondExpr e
  | _ => false

/-- Whether the body `ss`, up to its first `return`, has a form that only its text
tells from one that the compiler can evaluate. -/
def beyondBody : List Stmt → Bool
  | [] => false
  | .ifElse .. :: _ | .whileLoop .. :: _ | .discard _ :: _ => true
  | .ret e :: _ => e.any beyondExpr
  | .decl _ _ e :: rest => e.any beyondExpr || beyondBody rest
  | .assign _ e :: rest | .expr e :: rest => beyondExpr e || beyondBody rest
  | _ :: rest => beyondBody rest

/-- The decorators `ds` of a function with the body `body`, with a mark when the
body does not fit them (`unfitBody`). `dots` says whether the body has a `...`. -/
def markUnfit (ds : List Decorator) (body : List Stmt) (dots : Bool) : List Decorator :=
  if ds.any (·.level? == some .builtin) && beyondBody body ||
      ds.any (·.name == "unavailable") && !(dots && body matches [.pass]) then ds ++ [unfitBody]
  else ds

end MojoGrimoire.Parse
