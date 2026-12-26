import MojoGrimoire.Parse.Stmt
import MojoGrimoire.Parse.WrittenIndex

/-!
`Self` in the fields and methods of a struct.

Inside a struct's methods, its initializers and its destructor, the type
`Self` is the struct itself: in the types of parameters and results, of
the variables declared and of the literals `List[Self]()` and
`List[Self](…)`, and `Self(…)` constructs the struct. So does a call of a
method through the struct's name: `Self.m(…)` names the receiver `Self`
and calls the method `m` of the struct (#387). Written as a value, `Self` is
the struct's name too (#1596). The parser reads
`Self` as the name of a struct, and this pass replaces it, before
inference. The ruling on #191 brings `Self` as a parameter type into the
model, which every operator method that takes another value of its struct
needs. A field names the same struct, even under lists and arrays
(#203). Outside a struct `Self` stays unresolved (`unknownVariable`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- The type `t` with `Self` replaced by the struct `s`, also in the name of a
member written as a type, `Self.k`. -/
def Ty.withSelf (s : Name) : Ty → Ty
  | .struct "Self" => .struct s
  | .struct n => .struct (if n.startsWith "Self." then s ++ (n.drop 4).toString else indexWithSelf s n)
  | .list t => .list (Ty.withSelf s t)
  | .array t n => .array (Ty.withSelf s t) n
  | .fn ps r effect => .fn (FnParams.withSelf s ps) (Ty.withSelf s r) effect
  | t => t

/-- The parameters `ps` of a function type with `Self` replaced by `s`. -/
def FnParams.withSelf (s : Name) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => .cons x c (Ty.withSelf s t) (FnParams.withSelf s ps)
end

mutual
/-- The place `p` with `Self` replaced by `s`, at its root, where it is the
type as a value, and in its indices. -/
def Place.withSelf (s : Name) : Place → Place
  | .var x => .var (if x == "Self" then s else x)
  | .field p f => .field (Place.withSelf s p) f
  | .index p i => .index (Place.withSelf s p) (Expr.withSelf s i)
  | .transferred p => .transferred (Place.withSelf s p)
  | .deref x e => .deref x (Expr.withSelf s e)

/-- The expression `e` with `Self` replaced by `s` in its types. -/
def Expr.withSelf (s : Name) : Expr → Expr
  | .place p => .place (Place.withSelf s p)
  | .transfer p => .transfer (Place.withSelf s p)
  | .copy p => .copy (Place.withSelf s p)
  | .call f args => .call (if f == "Self" then s else f) (Expr.listWithSelf s args)
  | .method p m args => .method (Place.withSelf s p) m (Expr.listWithSelf s args)
  | .unary op a => .unary op (Expr.withSelf s a)
  | .binary op a b => .binary op (Expr.withSelf s a) (Expr.withSelf s b)
  | .list t es => .list (Ty.withSelf s t) (Expr.listWithSelf s es)
  | .listInit u es => .listInit (Ty.withSelf s u) (Expr.listWithSelf s es)
  | .callValue t c args => .callValue (Ty.withSelf s t) (Expr.withSelf s c) (Expr.listWithSelf s args)
  | .withDrops e pre early post => .withDrops (Expr.withSelf s e) pre early post
  | e => e

/-- The expressions `es` with `Self` replaced by `s` in their types. -/
def Expr.listWithSelf (s : Name) : List Expr → List Expr
  | [] => []
  | e :: es => Expr.withSelf s e :: Expr.listWithSelf s es
end

mutual
/-- The statement `st` with `Self` replaced by `s` in its types. -/
def Stmt.withSelf (s : Name) : Stmt → Stmt
  | .decl x t init => .decl x (Ty.withSelf s t) (init.map (Expr.withSelf s))
  | .refDecl x e => .refDecl x (Expr.withSelf s e)
  | .assign p e => .assign (Place.withSelf s p) (Expr.withSelf s e)
  | .expr e => .expr (Expr.withSelf s e)
  | .discard e => .discard (Expr.withSelf s e)
  | .print args => .print (Expr.listWithSelf s args)
  | .ifElse c a b => .ifElse (Expr.withSelf s c) (Stmt.blockWithSelf s a) (Stmt.blockWithSelf s b)
  | .whileLoop c body => .whileLoop (Expr.withSelf s c) (Stmt.blockWithSelf s body)
  | .ret value => .ret (value.map (Expr.withSelf s))
  | st => st

/-- The statements `b` with `Self` replaced by `s` in their types. -/
def Stmt.blockWithSelf (s : Name) : List Stmt → List Stmt
  | [] => []
  | st :: rest => Stmt.withSelf s st :: Stmt.blockWithSelf s rest
end

/-- References to `Self` in a method's signature denote its own struct,
including when another struct's field type uses that method. -/
def FunDecl.withSelfSignature (s : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p => { p with ty := Ty.withSelf s p.ty },
            result := Ty.withSelf s fd.result, raises := fd.raises.map (Ty.withSelf s) }

/-- The method `fd` of the struct `s` with `Self` replaced by `s` in its
parameters, its result and its body. -/
def FunDecl.withSelf (s : Name) (fd : FunDecl) : FunDecl :=
  { FunDecl.withSelfSignature s fd with body := Stmt.blockWithSelf s fd.body }

/-- Resolve `Self` in field types, including for the overload check that
compares an initializer with the fields before inference (#203). -/
def StructDecl.withSelfFields (sd : StructDecl) : StructDecl :=
  { sd with fields := sd.fields.map fun (x, t) => (x, Ty.withSelf sd.name t) }

/-- The program `prog` with `Self` replaced by each struct in its fields,
methods, initializers and destructor. -/
def resolveSelf (prog : Program) : Program :=
  { prog with structs := prog.structs.map fun sd =>
      { StructDecl.withSelfFields sd with
        init := sd.init.map (FunDecl.withSelf sd.name),
        deinit := sd.deinit.map (Stmt.blockWithSelf sd.name),
        methods := sd.methods.map (FunDecl.withSelf sd.name),
        replacedInits := sd.replacedInits.map (FunDecl.withSelf sd.name) } }

end MojoGrimoire.Parse
