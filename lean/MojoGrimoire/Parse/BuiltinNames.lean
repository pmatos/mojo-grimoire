import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Program
import MojoGrimoire.Core.TextView
import MojoGrimoire.Parse.Declares
import MojoGrimoire.Parse.SystemSource

/-!
The builtin type names that a program's struct takes.

The parser reads `Int`, `Bool`, `String` and `None`, and `List[…]` and `Array[…]`, as
the builtin types. The compiler resolves a name in a type to a declaration
of the program first, so a struct named `Int`, `Bool` or `String` shadows the builtin
type, and every such name in a type of the program is the struct, wherever
it stands, before the struct's declaration too (#452). No declaration may
bind `None` (`MojoGrimoire.Parse.bindingName`), so no struct takes its name. `List[…]` and `Array[…]` of a struct of that
name are outside the subset (`MojoGrimoire.Parse.shadowApplication`), since
the struct takes no type arguments and the compiler rejects the application.

This pass rebinds the shadowed names in the types that the program writes,
before `Self` is resolved and before inference writes the types that it
does not. A literal's type is not rebound: an `IntLiteral` or a `Bool`
stays the builtin, which `Int(…)` of a struct of that name does not take,
as the compiler reports it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the program declares a struct named `n`. -/
def declaresStruct (prog : Program) (n : Name) : Bool :=
  prog.structs.any (·.name == n)

mutual
/-- The type `t` with the names of the builtin types that the program
declares as structs bound to those structs: the number types, `Bool` and `String`, itself and in
the elements of a list, an array or a view and the target of a pointer. `List[…]` or `Array[…]` of a struct of
that name stays the builtin list or array here, since such a program is
outside the subset before the checker sees it. -/
def Ty.bindBuiltin (prog : Program) : Ty → Ty
  | .num t => if declaresStruct prog t.name then .struct t.name else .num t
  | .bool => if declaresStruct prog "Bool" then .struct "Bool" else .bool
  | .string => if declaresStruct prog "String" then .struct "String" else .string
  | .struct "Never" => .struct (if declaresStruct prog "Never" then "Never" else neverName)
  | .struct "StaticString" => if declaresStruct prog "StaticString" then .struct "StaticString" else staticText
  | .struct "$None" => .noneType
  | .struct "NoneType" => if declaresStruct prog "NoneType" then .struct "NoneType" else noneTy
  | .struct "Codepoint" => if declaresStruct prog "Codepoint" then .struct "Codepoint" else codepointTy
  | .struct "Byte" => if declaresStruct prog "Byte" then .struct "Byte" else .num (.int .uint8)
  | .list t => .list (Ty.bindBuiltin prog t)
  | .array t n => .array (Ty.bindBuiltin prog t) n
  | .fn ps r effect => .fn (FnParams.bindBuiltin prog ps) (Ty.bindBuiltin prog r) effect
  | .struct "StringSlice[]" =>
    if declaresStruct prog "StringSlice" then .struct "StringSlice" else textSpan
  | t@(.listIter u k) =>
    if isTextSpan t then if declaresStruct prog "StringSpan" then .struct "StringSpan" else t
    else .listIter (Ty.bindBuiltin prog u) k
  | t => t

/-- The parameters `ps` of a function type with the types in them bound. -/
def FnParams.bindBuiltin (prog : Program) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps =>
    -- `raises Error` is `raises` alone.
    if x == some raisesName && t == .struct "Error" && !declaresStruct prog "Error" then FnParams.bindBuiltin prog ps
    else .cons x c (Ty.bindBuiltin prog t) (FnParams.bindBuiltin prog ps)
end

mutual
/-- The place `p` with the types in its indices bound. -/
def Place.bindBuiltin (prog : Program) : Place → Place
  | .var x => .var x
  | .field p f => .field (Place.bindBuiltin prog p) f
  | .index p i => .index (Place.bindBuiltin prog p) (Expr.bindBuiltin prog i)
  | .transferred p => .transferred (Place.bindBuiltin prog p)
  | .deref x e => .deref x (Expr.bindBuiltin prog e)

/-- The expression `e` with the types in it bound. -/
def Expr.bindBuiltin (prog : Program) : Expr → Expr
  | .place p => .place (Place.bindBuiltin prog p)
  | .transfer p => .transfer (Place.bindBuiltin prog p)
  | .copy p => .copy (Place.bindBuiltin prog p)
  | .call f args => .call f (Expr.listBindBuiltin prog args)
  | .method p m args => .method (Place.bindBuiltin prog p) m (Expr.listBindBuiltin prog args)
  | .unary op a => .unary op (Expr.bindBuiltin prog a)
  | .binary op a b => .binary op (Expr.bindBuiltin prog a) (Expr.bindBuiltin prog b)
  | .list u es => .list (Ty.bindBuiltin prog u) (Expr.listBindBuiltin prog es)
  | .listInit u es => .listInit (Ty.bindBuiltin prog u) (Expr.listBindBuiltin prog es)
  | .callValue t c args =>
    .callValue (Ty.bindBuiltin prog t) (Expr.bindBuiltin prog c) (Expr.listBindBuiltin prog args)
  | .withDrops e pre early post => .withDrops (Expr.bindBuiltin prog e) pre early post
  | e => e

/-- The expressions `es` with their types bound. -/
def Expr.listBindBuiltin (prog : Program) : List Expr → List Expr
  | [] => []
  | e :: es => Expr.bindBuiltin prog e :: Expr.listBindBuiltin prog es
end

mutual
/-- The statement `st` with the types in it bound. -/
def Stmt.bindBuiltin (prog : Program) : Stmt → Stmt
  | .decl x t init => .decl x (Ty.bindBuiltin prog t) (init.map (Expr.bindBuiltin prog))
  | .refDecl x e => .refDecl x (Expr.bindBuiltin prog e)
  | .assign p e => .assign (Place.bindBuiltin prog p) (Expr.bindBuiltin prog e)
  | .expr e => .expr (Expr.bindBuiltin prog e)
  | .discard e => .discard (Expr.bindBuiltin prog e)
  | .print args => .print (Expr.listBindBuiltin prog args)
  | .ifElse c a b =>
    (.ifElse (Expr.bindBuiltin prog c) (Stmt.blockBindBuiltin prog a) (Stmt.blockBindBuiltin prog b))
  | .whileLoop c body => (.whileLoop (Expr.bindBuiltin prog c) (Stmt.blockBindBuiltin prog body))
  | .ret value => .ret (value.map (Expr.bindBuiltin prog))
  | st => st

/-- The statements `b` with their types bound. -/
def Stmt.blockBindBuiltin (prog : Program) : List Stmt → List Stmt
  | [] => []
  | st :: rest => Stmt.bindBuiltin prog st :: Stmt.blockBindBuiltin prog rest
end

/-- The function `fd` with the types of its parameters, its result and its
body bound, those that its variables hide too. -/
def FunDecl.bindNames (prog : Program) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p => { p with ty := Ty.bindBuiltin prog p.ty },
            result := Ty.bindBuiltin prog fd.result, raises := fd.raises.map (Ty.bindBuiltin prog),
            body := Stmt.blockBindBuiltin prog fd.body }

/-- The names of builtin types that this pass alone binds. -/
def lateNames : List Name := ["Byte", "Codepoint", "NoneType", "StaticString", "StringSlice"]

/-- Those of `lateNames` that a parameter or a variable of the function `fd` hides
in some of it. -/
def FunDecl.hidesLate (fd : FunDecl) : List Name :=
  lateNames.filter fun x => fd.params.any (·.name == x) || blockDeclares x fd.body

/-- The function `fd` with the types that it names bound (`FunDecl.bindNames`),
but for the names that a variable hides in some of it (`FunDecl.hidesLate`). They
stay names, as those of structs do, until the hidden ones are marked
(`MojoGrimoire.Parse.FunDecl.markNames`). -/
def FunDecl.bindBuiltin (prog : Program) (fd : FunDecl) : FunDecl :=
  let own := (FunDecl.hidesLate fd).map fun x =>
    { name := x, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none, methods := [] }
  FunDecl.bindNames { prog with structs := own ++ prog.structs } fd

/-- The struct `sd` with the types of its fields, initializers, destructor
and methods bound. -/
def StructDecl.bindBuiltin (prog : Program) (sd : StructDecl) : StructDecl :=
  { sd with fields := sd.fields.map fun (x, t) => (x, Ty.bindBuiltin prog t),
            init := sd.init.map (FunDecl.bindBuiltin prog),
            deinit := sd.deinit.map (Stmt.blockBindBuiltin prog),
            methods := sd.methods.map (FunDecl.bindBuiltin prog),
            replacedInits := sd.replacedInits.map (FunDecl.bindBuiltin prog) }

/-- The program `prog` with the names of the builtin types that its structs
take bound to those structs, in every type that the program writes. -/
def bindBuiltinNames (prog : Program) : Program :=
  { prog with structs := prog.structs.map (StructDecl.bindBuiltin prog),
              funs := prog.funs.map (FunDecl.bindBuiltin prog) }

end MojoGrimoire.Parse
