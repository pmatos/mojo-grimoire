import MojoGrimoire.Core.Comptime
import MojoGrimoire.Core.Program

/-!
A constant and another name of its block (#1810).

A block declares each name once, be it a constant, a variable or a name that a
pattern binds. A constant that comes second, or a variable after a constant,
is the error `duplicate`. The blocks inside may use the name again. Two
variables are not looked at here.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- The names that the statement declares in its block, each with whether it is
a constant. -/
def declaredNames : Stmt → List (Name × Bool)
  | .decl x .. => match constName? x with
    | some xs => if xs.startsWith "$" then [] else (xs.splitOn ", ").map (·, true)
    | none => if x.startsWith "$" then [] else [(x, false)]
  | .refDecl x _ => if x.startsWith "$" then [] else [(x, false)]
  | _ => []

/-- The first name of `new` that one before it in `new` or in `seen` has too,
where one of the two is a constant. -/
def redeclared? (seen : List (Name × Bool)) : List (Name × Bool) → Option Name
  | [] => none
  | (x, c) :: rest =>
    if seen.any fun (y, d) => x == y && (c || d) then some x else redeclared? ((x, c) :: seen) rest

/-- A statement that is rejected because it declares `x` twice: in the place of
`s`, whose value comes first where it is the one of a variable. -/
def twiceDeclared (x : Name) (s : Stmt) : Stmt :=
  let first := match s with
    | .decl y .. => if y == x then s else .decl x .int (some (.int 0))
    | _ => .decl x .int (some (.int 0))
  .ifElse (.bool true) [first, .decl x .int (some (.int 0))] []

mutual
/-- The statement with an error for each constant in it that shares its name
with another declaration of its block. -/
def onceDeclaredIn : Stmt → Stmt
  | .ifElse c a b => .ifElse c (onceDeclared [] a) (onceDeclared [] b)
  | .whileLoop c@(.call "$ctfor" _) (s@(.decl x _ _) :: body) => .whileLoop c (s :: onceDeclared [(x, true)] body)
  | .whileLoop c body => .whileLoop c (onceDeclared [] body)
  | s => s

/-- The statements of a block with such errors, where `seen` holds the names
that the block has already. -/
def onceDeclared (seen : List (Name × Bool)) : List Stmt → List Stmt
  | [] => []
  | s :: ss =>
    let new := declaredNames s
    match redeclared? seen new with
    | some x => twiceDeclared x s :: onceDeclared seen ss
    | none => onceDeclaredIn s :: onceDeclared (new ++ seen) ss
end

end MojoGrimoire.Comptime
