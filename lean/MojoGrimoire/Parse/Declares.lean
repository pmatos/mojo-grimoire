import MojoGrimoire.Core.Syntax

/-!
Whether a body declares a variable, which hides a function of that
name from the calls of the body.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- Whether the statement declares a variable `x`, in a block of its own too. -/
def stmtDeclares (x : Name) : Stmt → Bool
  | .decl y .. | .refDecl y _ => x == y
  | .ifElse _ a b => blockDeclares x a || blockDeclares x b
  | .whileLoop _ b => blockDeclares x b
  | _ => false

/-- Whether one of the statements declares a variable `x` (`stmtDeclares`). -/
def blockDeclares (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => stmtDeclares x s || blockDeclares x rest
end

end MojoGrimoire.Parse
