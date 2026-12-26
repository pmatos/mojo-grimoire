import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.SystemSource

/-!
The names `stdout`, `stderr` and `stdin` in the bodies of a program (#1821).
Each is a constant, whose value a call of `descriptorSources` makes, unless a
variable of the program hides it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The call of the output `x` itself with the arguments `args`: that of a value
which is no function. -/
def outputCall (x : Name) (args : List Expr) : Expr :=
  .callValue (.struct (appliedName "BorrowedFileDescriptor" [])) (.call ("$" ++ x) []) args

/-- The place `p` with a new value at its root in place of one of `outputs`, which
are the names of `descriptorSources` that no declaration hides. -/
def bindOutputPlace (outputs : List Name) : Place → Place
  | .var x => if outputs.contains x then .deref "$refOutput" (.call ("$" ++ x) []) else .var x
  | .field p f => .field (bindOutputPlace outputs p) f
  | .index p i => .index (bindOutputPlace outputs p) i
  | .transferred p => .transferred (bindOutputPlace outputs p)
  | p => p

/-- The expression `e` with a new value in place of one of `outputs`
(`bindOutputPlace`). Each is a constant: `x^` fails as the transfer of any other
does, and `x += e` as that to any declaration. A call `x()` is one of a value
that is no function. -/
def bindOutput (outputs : List Name) (e : Expr) : Expr :=
  match e with
  | .place (.var x) => if outputs.contains x then .call ("$" ++ x) [] else e
  | .transfer (.var x) => if outputs.contains x then .transfer (.deref "$refOutput" (.str "")) else e
  | .transfer p => .transfer (bindOutputPlace outputs p)
  | .place p => .place (bindOutputPlace outputs p)
  | .copy p => .copy (bindOutputPlace outputs p)
  | .method p m args => .method (bindOutputPlace outputs p) m args
  | .call x (.call f [] :: rest) =>
    if x.endsWith "=" && outputs.any ("$" ++ · == f) then .call x (.place (.var f) :: rest)
    else if outputs.contains x then outputCall x (.call f [] :: rest) else e
  | .call x args => if outputs.contains x then outputCall x args else e
  | e => e

mutual
/-- The statement `s` with `bindOutput` of `outputs` in its expressions. One that
assigns to such a name assigns to a declaration, which nothing can change. -/
def bindOutputsIn (outputs : List Name) : Stmt → Stmt
  | .ifElse c a b => .ifElse (Expr.mapIn id (bindOutput outputs) c) (bindOutputs outputs a) (bindOutputs outputs b)
  | .whileLoop c b => .whileLoop (Expr.mapIn id (bindOutput outputs) c) (bindOutputs outputs b)
  | .assign (.var x) e =>
    .assign (.var (if outputs.contains x then "$" ++ x else x)) (Expr.mapIn id (bindOutput outputs) e)
  -- A constant has no place that a reference could name.
  | .refDecl y (.place (.var x)) =>
    .refDecl y (if !outputs.contains x then .place (.var x) else if y.startsWith "$" then .call ("$" ++ x) [] else .str "")
  | .assign p e => .assign (bindOutputPlace outputs (Place.mapIn id (bindOutput outputs) p)) (Expr.mapIn id (bindOutput outputs) e)
  | s => Stmt.mapIn id (bindOutput outputs) s

/-- The statements of a block as `bindOutputsIn` gives them. A variable hides the
name after its declaration, up to the end of the block. -/
def bindOutputs (outputs : List Name) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let left := match s with
      | .decl y .. | .refDecl y _ => outputs.filter (· != y)
      | _ => outputs
    bindOutputsIn outputs s :: bindOutputs left rest
end

end MojoGrimoire.Parse
