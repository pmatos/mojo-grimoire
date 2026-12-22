import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Check.Env

/-!
Fields of the type `List` (#1039).

Where no variable named `List` is in scope, and the program declares no
struct and no function of that name, `List.a` is a field of the type. This
pass puts the root `missingAttrRoot` of the field in place of the name, so
that the checker reports the field's own error where it looks the name up.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The place `p` with each field of `List` under its root. -/
def Place.markListFields : Place → Place
  | .var x => .var x
  | .field (.var "List") a => .field (.var (missingAttrRoot "List" a)) a
  | .field p f => .field (Place.markListFields p) f
  | .index p i => .index (Place.markListFields p) (Expr.markListFields i)
  | .transferred p => .transferred (Place.markListFields p)
  | .deref x e => .deref x (Expr.markListFields e)

/-- The expression `e` with each field of `List` under its root, a method
call on the name `List` included. -/
def Expr.markListFields : Expr → Expr
  | .place p => .place (Place.markListFields p)
  | .transfer p => .transfer (Place.markListFields p)
  | .copy p => .copy (Place.markListFields p)
  | .call f args => .call f (Expr.listMarkListFields args)
  | .method (.var "List") m args =>
    .method (.var (missingAttrRoot "List" m)) m (Expr.listMarkListFields args)
  | .method p m args => .method (Place.markListFields p) m (Expr.listMarkListFields args)
  | .unary op a => .unary op (Expr.markListFields a)
  | .binary op a b => .binary op (Expr.markListFields a) (Expr.markListFields b)
  | .list t es => .list t (Expr.listMarkListFields es)
  | .listInit u es => .listInit u (Expr.listMarkListFields es)
  | .withDrops e pre early post => .withDrops (Expr.markListFields e) pre early post
  | .temp x e => .temp x (Expr.markListFields e)
  | e => e

/-- The expressions `es` with each field of `List` under its root. -/
def Expr.listMarkListFields : List Expr → List Expr
  | [] => []
  | e :: es => Expr.markListFields e :: Expr.listMarkListFields es
end

mutual
/-- The statement `st`, in whose scope there is no variable `List`, with
each field of `List` under its root. -/
def Stmt.markListFields : Stmt → Stmt
  | .decl x t init => .decl x t (init.map Expr.markListFields)
  | .refDecl x e => .refDecl x (Expr.markListFields e)
  | .assign p e => .assign (Place.markListFields p) (Expr.markListFields e)
  | .expr e => .expr (Expr.markListFields e)
  | .discard e => .discard (Expr.markListFields e)
  | .print args => .print (Expr.listMarkListFields args)
  | .ifElse c a b =>
    .ifElse (Expr.markListFields c) (Stmt.blockMarkListFields a) (Stmt.blockMarkListFields b)
  | .whileLoop c body => .whileLoop (Expr.markListFields c) (Stmt.blockMarkListFields body)
  | .ret value => .ret (value.map Expr.markListFields)
  | st => st

/-- The statements `b` with each field of `List` under its root, up to a
declaration of a variable `List`, whose initializer comes before it. -/
def Stmt.blockMarkListFields : List Stmt → List Stmt
  | [] => []
  | .decl "List" t init :: rest => .decl "List" t (init.map Expr.markListFields) :: rest
  | .refDecl "List" e :: rest => .refDecl "List" (Expr.markListFields e) :: rest
  | st :: rest => Stmt.markListFields st :: Stmt.blockMarkListFields rest
end

/-- The function `fd` with each field of `List` in its body under its root,
unless a parameter is named `List`. -/
def FunDecl.markListFields (fd : FunDecl) : FunDecl :=
  if fd.params.any (·.name == "List") then fd
  else { fd with body := Stmt.blockMarkListFields fd.body }

/-- The program `prog` with each field of the type `List` under its root, in
its functions, and in the methods, initializer and destructor of each
struct. A struct or a function named `List` is what the name stands for, so
such a program is left as it is. -/
def markPreludeFields (prog : Program) : Program :=
  if (findStruct prog "List").isSome || (findFun prog "List").isSome then prog
  else
    { prog with
      structs := prog.structs.map fun sd =>
        { sd with init := sd.init.map FunDecl.markListFields,
                  replacedInits := sd.replacedInits.map FunDecl.markListFields,
                  deinit := sd.deinit.map Stmt.blockMarkListFields,
                  methods := sd.methods.map FunDecl.markListFields }
      funs := prog.funs.map FunDecl.markListFields }

end MojoGrimoire.Parse
