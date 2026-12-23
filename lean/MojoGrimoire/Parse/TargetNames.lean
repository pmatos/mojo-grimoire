import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Parse.Shadows

/-!
The names that a comprehension binds (#1826).

Each `for` of a comprehension opens a scope, which holds the clauses after it
and the element. Its names are new variables, whatever the statement
around the comprehension knows by the same names. So each takes a name
of its own, as a declaration that shadows another does (`shadowName`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- The place `p` with each expression `e` in it for which `f e` is an action
replaced by what that gives, the first in the text first. -/
def Place.visit {m : Type → Type} [Monad m] (f : Expr → Option (m Expr)) : Place → m Place
  | .var x => pure (.var x)
  | .field p a => return .field (← Place.visit f p) a
  | .index p i => return .index (← Place.visit f p) (← Expr.visit f i)
  | .transferred p => return .transferred (← Place.visit f p)
  | .deref x e => return .deref x (← Expr.visit f e)

/-- The expression `e` with each expression in it for which `f` is an action
replaced by what that gives, the first in the text first. Such an expression
is not searched itself. -/
def Expr.visit {m : Type → Type} [Monad m] (f : Expr → Option (m Expr)) (e : Expr) : m Expr :=
  match f e with
  | some r => r
  | none => match e with
    | .place p => return .place (← Place.visit f p)
    | .transfer p => return .transfer (← Place.visit f p)
    | .copy p => return .copy (← Place.visit f p)
    | .call g args => return .call g (← Expr.listVisit f args)
    | .callValue t c args => return .callValue t (← Expr.visit f c) (← Expr.listVisit f args)
    | .method p g args => return .method (← Place.visit f p) g (← Expr.listVisit f args)
    | .unary op a => return .unary op (← Expr.visit f a)
    | .binary op a b => return .binary op (← Expr.visit f a) (← Expr.visit f b)
    | .list t es => return .list t (← Expr.listVisit f es)
    | .listInit t es => return .listInit t (← Expr.listVisit f es)
    | .withDrops a pre early post => return .withDrops (← Expr.visit f a) pre early post
    | .temp x a => return .temp x (← Expr.visit f a)
    | e => pure e

/-- The expressions `es`, each as `Expr.visit` gives it. -/
def Expr.listVisit {m : Type → Type} [Monad m] (f : Expr → Option (m Expr)) : List Expr → m (List Expr)
  | [] => pure []
  | e :: es => return (← Expr.visit f e) :: (← Expr.listVisit f es)
end

/-- The statement `s` with its own expressions as `Expr.visit` gives them, but
not those in the blocks it holds. -/
def Stmt.visit {m : Type → Type} [Monad m] (f : Expr → Option (m Expr)) : Stmt → m Stmt
  | .decl x t (some e) => return .decl x t (some (← Expr.visit f e))
  | .refDecl x e => return .refDecl x (← Expr.visit f e)
  | .assign p e => return .assign (← Place.visit f p) (← Expr.visit f e)
  | .expr e => return .expr (← Expr.visit f e)
  | .discard e => return .discard (← Expr.visit f e)
  | .print es => return .print (← Expr.listVisit f es)
  | .ret (some e) => return .ret (some (← Expr.visit f e))
  | .ifElse c a b => return .ifElse (← Expr.visit f c) a b
  | .whileLoop c body => return .whileLoop (← Expr.visit f c) body
  | s => pure s

mutual
/-- The names in the pattern `e`, `_` not among them. -/
def patternVars : Expr → List Name
  | .place (.var x) => if x == "_" then [] else [x]
  | .call _ ps => patternVarsIn ps
  | _ => []

/-- The names in each of the patterns `ps`. -/
def patternVarsIn : List Expr → List Name
  | [] => []
  | p :: ps => patternVars p ++ patternVarsIn ps
end

/-- What the name of a variable that a comprehension binds has after the one
that the program gives it. -/
def eachMark : Name := "$each"

/-- How deep the clauses of comprehensions nest at most. -/
def clauseDepth : Nat := 1000

/-- What stands for `e` when it is a `for` of a comprehension: the same with a
new name for each that it binds, which the counter keeps apart, in it, in the
clauses after it and in the element. `depth` bounds how deep it looks. -/
def freshTargets : Nat → Expr → Option (StateM Nat Expr)
  | depth + 1, .call f [target, source, e] =>
    if (loopBinding? f).isNone then none else some do
      let source ← Expr.visit (freshTargets depth) source
      let k ← get
      let names := (patternVars target).eraseDups
      set (k + names.length)
      let scope : Scopes := [names.zipIdx.map fun (x, i) => (x, shadowName (x ++ eachMark) (k + i))]
      return .call f [Expr.unshadow scope target, source,
        ← Expr.visit (freshTargets depth) (Expr.unshadow scope e)]
  | _, _ => none

end MojoGrimoire.Parse
