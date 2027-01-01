import MojoGrimoire.Check.TraitDecls
import MojoGrimoire.Parse.Writers
import MojoGrimoire.Parse.Hashing

/-!
The methods that a struct takes from the traits it conforms to (#1333).

A trait's default method runs on every struct that conforms to the trait
and declares no method of its name, with `self` that struct. A trait that
inherits another has the methods of the other too, so that its defaults
may call them. Both are copies of the trait's declaration, with the
trait's type, which a default's `self` and `Self` have, replaced by the
type of the struct or trait that takes it. A copy is no member that the
program declares: it is checked where its trait stands, once, with the
trait as the type of `self`, and the order of the struct's members leaves
it out.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The place `p` with the struct `a` replaced in the types it holds. -/
def Place.renameStruct (a b : Name) : Place → Place
  | .var x => .var x
  | .field p f => .field (Place.renameStruct a b p) f
  | .index p i => .index (Place.renameStruct a b p) (Expr.renameStruct a b i)
  | .transferred p => .transferred (Place.renameStruct a b p)
  | .deref x e => .deref x (Expr.renameStruct a b e)

/-- The expression `e` with the struct `a` replaced in the types it holds. -/
def Expr.renameStruct (a b : Name) : Expr → Expr
  | .place p => .place (Place.renameStruct a b p)
  | .transfer p => .transfer (Place.renameStruct a b p)
  | .copy p => .copy (Place.renameStruct a b p)
  | .call f args => .call f (Expr.listRenameStruct a b args)
  | .method p m args => .method (Place.renameStruct a b p) m (Expr.listRenameStruct a b args)
  | .unary op x => .unary op (Expr.renameStruct a b x)
  | .binary op x y => .binary op (Expr.renameStruct a b x) (Expr.renameStruct a b y)
  | .list u es => .list (Ty.renameStruct a b u) (Expr.listRenameStruct a b es)
  | .listInit u es => .listInit (Ty.renameStruct a b u) (Expr.listRenameStruct a b es)
  | .callValue t c args =>
    .callValue (Ty.renameStruct a b t) (Expr.renameStruct a b c) (Expr.listRenameStruct a b args)
  | .withDrops x pre early post =>
    .withDrops (Expr.renameStruct a b x) (pre.map (Place.renameStruct a b))
      (early.map (Place.renameStruct a b)) (post.map (Place.renameStruct a b))
  | .temp x v => .temp x (Expr.renameStruct a b v)
  | e => e

/-- The expressions `es` with the struct `a` replaced. -/
def Expr.listRenameStruct (a b : Name) : List Expr → List Expr
  | [] => []
  | e :: es => Expr.renameStruct a b e :: Expr.listRenameStruct a b es
end

mutual
/-- The statement `st` with the struct `a` replaced in the types it holds. -/
def Stmt.renameStruct (a b : Name) : Stmt → Stmt
  | .decl x t init => .decl x (Ty.renameStruct a b t) (init.map (Expr.renameStruct a b))
  | .refDecl x e => .refDecl x (Expr.renameStruct a b e)
  | .assign p e => .assign (Place.renameStruct a b p) (Expr.renameStruct a b e)
  | .expr e => .expr (Expr.renameStruct a b e)
  | .discard e => .discard (Expr.renameStruct a b e)
  | .print args => .print (Expr.listRenameStruct a b args)
  | .ifElse c x y =>
    .ifElse (Expr.renameStruct a b c) (Stmt.blockRenameStruct a b x) (Stmt.blockRenameStruct a b y)
  | .whileLoop c body => .whileLoop (Expr.renameStruct a b c) (Stmt.blockRenameStruct a b body)
  | .ret value => .ret (value.map (Expr.renameStruct a b))
  | .drop p => .drop (Place.renameStruct a b p)
  | .dropIfPresent p => .dropIfPresent (Place.renameStruct a b p)
  | st => st

/-- The statements `body` with the struct `a` replaced. -/
def Stmt.blockRenameStruct (a b : Name) : List Stmt → List Stmt
  | [] => []
  | st :: rest => Stmt.renameStruct a b st :: Stmt.blockRenameStruct a b rest
end

/-- The method `fd` of the trait `a` as a method of `b`: the trait's type
replaced by `b`'s in its parameters, its result and its body. -/
def FunDecl.renameStruct (a b : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p => { p with ty := Ty.renameStruct a b p.ty },
            result := Ty.renameStruct a b fd.result, raises := fd.raises.map (Ty.renameStruct a b),
            body := Stmt.blockRenameStruct a b fd.body }

/-- Whether the method `fd` that the struct `s` takes from the trait `tr` is static there, where several
may have its name. -/
def givesStatic (tr : StructDecl) (s : Name) (fd : FunDecl) : Bool :=
  let params (fd : FunDecl) := (FunDecl.renameStruct tr.name s fd).params
  tr.withStatics.any fun (gd, static) => static && gd.name == fd.name && params gd == params fd

/-- The methods that `sd` takes from the traits `ts`: each method of a
trait, by its order, that `sd` does not declare by name and that no earlier
trait gave, as a method of `sd`. For a struct only the defaults are
taken; a trait takes the requirements too, which stay required. -/
def takenMethods (sd : StructDecl) (ts : List StructDecl) : List FunDecl × List Name :=
  ts.foldl (fun (acc : List FunDecl × List Name) t =>
    t.methods.foldl (fun (acc : List FunDecl × List Name) fd =>
      let required := t.requires fd
      if sd.methods.any (·.name == fd.name) || acc.1.any (·.name == fd.name) then acc
      else if required && !sd.trait then acc
      else (acc.1 ++ [FunDecl.renameStruct t.name sd.name fd],
            if required then acc.2 ++ [fd.name] else acc.2)) acc) ([], [])

/-- Whether `sd` is trivially register-passable once the traits `ts` it conforms
to are counted: a trait that inherits `TrivialRegisterPassable` makes it so, as
declaring it does. -/
def inheritsTrivial (sd : StructDecl) (ts : List StructDecl) : Bool :=
  sd.registerPassable || ts.any (·.conformances.contains "TrivialRegisterPassable")

/-- How the values of `sd` are copied once the traits `ts` it conforms to
are counted: a trait that inherits `ImplicitlyCopyable` or `Copyable`
makes them copyable so, as declaring it does, and so does one that inherits
`TrivialRegisterPassable`. -/
def inheritedCopying (sd : StructDecl) (ts : List StructDecl) : Copying :=
  let names := ts.flatMap (·.conformances)
  if sd.copying == .implicit || inheritsTrivial sd ts || names.contains "ImplicitlyCopyable" then .implicit
  else if sd.copying == .explicit || names.contains "Copyable" then .explicit
  else sd.copying

/-- The declaration `sd` with the methods it takes from its traits
(`takenMethods`) after its own, outside the order of its members, each
static when its trait's is, and copied as those traits say
(`inheritedCopying`, `inheritsTrivial`). -/
def StructDecl.withTraitMethods (prog : Program) (sd : StructDecl) : StructDecl :=
  let ts := conformedTraits prog sd
  let (methods, required) := takenMethods sd ts
  { sd with methods := sd.methods ++ methods, required := sd.required ++ required,
            copying := inheritedCopying sd ts,
            registerPassable := inheritsTrivial sd ts,
            statics := sd.statics ++ (methods.map (·.name)).filter fun m => ts.any (·.statics.contains m) }

/-- The decorators of the methods that the declaration `sd` takes from its
traits (`takenMethods`): those that the trait's own have. -/
def takenDecorators (prog : Program) (sd : StructDecl) : List (Name × List Decorator) :=
  if prog.decorators.isEmpty then [] else
  let ts := conformedTraits prog sd
  (takenMethods sd ts).1.filterMap fun fd =>
    (ts.findSome? fun t => prog.decorators.lookup (t.name ++ "." ++ fd.name)).map (sd.name ++ "." ++ fd.name, ·)

/-- The program `prog` with the methods that each of its structs and traits
takes from the traits it conforms to or inherits, and their decorators, then the methods that
compare the values of a type with cases (`withCaseEquality`), the writers of the
structs that declare `Writable` (`withWriters`) and the `__hash__` of those
that declare `Hashable` (`withHash`). -/
def supplyTraitMethods (prog : Program) : Program :=
  let taken := { prog with
    structs := prog.structs.map (StructDecl.withTraitMethods prog)
    decorators := prog.decorators ++ prog.structs.flatMap (takenDecorators prog) }
  { taken with structs := taken.structs.map fun sd => withHash taken (withWriters taken (withCaseEquality taken sd)) }

end MojoGrimoire.Parse
