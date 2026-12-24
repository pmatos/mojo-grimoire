import MojoGrimoire.Check.ViewMethods
import MojoGrimoire.Check.TextViewOps
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.TargetNames
import MojoGrimoire.Parse.ViewRoots

/-!
A text made of bytes that a statement then changes (#1820).

`StringSpan(unsafe_from_utf8=b)` shows the bytes `b` where they are, so a
change of one of them changes the text. A view of a text in the model holds the
text that it showed when it was made, which is right for the bytes of a
`String`, since nothing may change those while the view is in use. A variable
that holds a text of the elements of a list, an array or a pointer, with a
change of such an element where the variable is in scope, is outside the
subset. So is a variable that holds a list literal of views, with a later use of
the text that they show.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `test` holds of `e` or of an expression in it. -/
def Expr.someHolds (test : Expr → Bool) (e : Expr) : Bool :=
  ((Expr.visit (m := StateM Bool) (fun e => if test e then some (do set true; pure e) else none) e).run false).2

/-- Whether `test` holds of an expression of the statement `st` itself, not of
those of its blocks. -/
def Stmt.someHolds (test : Expr → Bool) (st : Stmt) : Bool :=
  ((Stmt.visit (m := StateM Bool) (fun e => if test e then some (do set true; pure e) else none) st).run false).2

/-- Whether the elements of a value of type `t` are bytes that a program can
change. -/
def holdsBytes (t : Ty) : Bool :=
  t matches .list (.num (.int .uint8)) | .array (.num (.int .uint8)) _ | .listIter (.num (.int .uint8)) _

/-- Whether the place `p` holds bytes, or whose bytes it holds is not known. -/
def TyEnv.bytesPlace (prog : Program) (env : TyEnv) (p : Place) : Bool := (env.placeTy prog p).all holdsBytes

/-- Whether the place `p` is a byte in such a place, or an array of them. -/
def TyEnv.bytePlace (prog : Program) (env : TyEnv) : Place → Bool
  | .index p _ => env.bytesPlace prog p
  | p => (env.placeTy prog p).any fun t => t matches .array .. && holdsBytes t

/-- Whether the expression `e` gives a function or a method a byte that it may
change. -/
def TyEnv.givesByte (prog : Program) (env : TyEnv) : Expr → Bool
  | .call f args =>
    f != "print" && !(f.startsWith "String") && args.any fun
      | .place p => env.bytePlace prog p
      | _ => false
  | .method p m args =>
    changesView m && (env.placeTy prog p).all (fun t => t matches .listIter (.num (.int .uint8)) _) || args.any fun
      | .place p => env.bytePlace prog p
      | _ => false
  | _ => false

mutual
/-- Whether the statement `st`, as parsed, may change a byte of a list, an
array or a pointer, where the types `env` are in scope before it. -/
def Stmt.changesBytes (prog : Program) (env : TyEnv) : Stmt → Bool
  | .assign p e => env.bytePlace prog p || Expr.someHolds (env.givesByte prog) e
  | .refDecl _ (.place p) => env.bytePlace prog p
  | .ifElse c a b =>
    Expr.someHolds (env.givesByte prog) c || Stmt.anyChangesBytes prog env a || Stmt.anyChangesBytes prog env b
  | .whileLoop c body =>
    (match c with
      | .call f [.place p] => loopBinding? f == some .ref && env.bytesPlace prog p
      | _ => false) ||
    Expr.someHolds (env.givesByte prog) c || Stmt.anyChangesBytes prog env body
  | st => Stmt.someHolds (env.givesByte prog) st

/-- Whether a statement of the block `ss` may (`Stmt.changesBytes`). -/
def Stmt.anyChangesBytes (prog : Program) (env : TyEnv) : List Stmt → Bool
  | [] => false
  | s :: rest => Stmt.changesBytes prog env s || Stmt.anyChangesBytes prog env rest
end

/-- Whether the statement `st`, as parsed, gives a variable a text that may
show the bytes of a list, an array or a pointer: `env` has the types in scope
after it. -/
def TyEnv.keepsBytes (prog : Program) (env : TyEnv) (st : Stmt) : Bool :=
  let shows (x : Name) (e : Expr) : Bool :=
    (env.lookup x).any isTextSpan && Expr.someHolds (fun
      | .place p => (env.placeTy prog p).any holdsBytes
      | .method p _ _ => (env.placeTy prog p).any holdsBytes
      | _ => false) e
  match st with
  | .decl x _ (some e) | .refDecl x e | .assign (.var x) e => shows x e
  | _ => false

/-- The change of a byte that a text shows, which is outside the subset. -/
def outsideShownBytes := "a change of the bytes that a text shows"

/-- Whether the statement `st` in the block before the statements `rest`
gives a variable a text whose bytes a statement in its scope may change. -/
def TyEnv.changedText (prog : Program) (env : TyEnv) (st : Stmt) (rest : List Stmt) : Bool :=
  env.keepsBytes prog st && Stmt.anyChangesBytes prog env rest

/-- Whether one of the statements `rest` names a variable that one of `es`, the
elements of a list literal of views, is taken from, or it is not known which
that is. Nothing here follows what such an array shows, so a change of it would
not be seen. -/
def TyEnv.usesShown (env : TyEnv) (es : List Expr) (rest : List Stmt) : Bool :=
  es.any fun e => !(e matches .str _) && ((viewRoot [] 64 e).map fun p => (splitPlace p).1).all fun y =>
    (env.lookup y).any isView || Stmt.blockNames y rest

/-- Whether the statement `st`, before the statements `rest`, gives a variable a
list literal of views whose text one of them uses. The types `env` are in scope
after `st`. -/
def TyEnv.keepsViews (env : TyEnv) (st : Stmt) (rest : List Stmt) : Bool :=
  match st with
  | .decl x _ (some (.list _ es)) | .assign (.var x) (.list _ es) =>
    (env.lookup x).any (fun t => match t with
      | .array u _ => isView u
      | _ => false) && env.usesShown es rest
  | _ => false

end MojoGrimoire.Parse
