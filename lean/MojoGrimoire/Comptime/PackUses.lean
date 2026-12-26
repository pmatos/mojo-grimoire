import MojoGrimoire.Comptime.Bind
import MojoGrimoire.Core.Pack

/-!
Where the body of a function uses the arguments for `*a: *Ts`, whose types are
those that `*Ts` stands for (#1917).

An element `a[i]` is told by an index known at compile time. A declaration is
checked for any number of arguments, and there the text of the index tells which
element it is: `a[i]` twice is one place, and `a[0]` and `a[1]` are two.

The arguments for a `var *a` are destroyed together, after the last use of any
of them. So a use of all of them stands after each statement that uses one
(`withPackUses`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The text of the index of an element that is no index: all of `xs`. -/
def wholePack : String := ""

/-- The uses in the name `x`, which may have brackets, of what one of the names `xs`
stands for: the text of the index in `Ts[0]`, and `wholePack` for `a` itself. -/
def namePackUses (xs : List Name) (x : Name) : List String :=
  if xs.contains x then [wholePack] else match nameParts x with
    | some (g, [.brackets [(_, i)]]) => if xs.contains g then [Print.exprText 0 i] else []
    | some (g, .member k :: .brackets [(_, i)] :: _) => if xs.contains s!"{g}.{k}" then [Print.exprText 0 i] else []
    | _ => []

/-- The types in the type `t` that one of the names `xs` gives at an index, by its
text (`namePackUses`). -/
def typePackUses (xs : List Name) : Ty → List String
  | .struct s => if xs.contains s then [] else namePackUses xs s
  | .list t | .array t _ | .listIter t _ => typePackUses xs t
  | _ => []

mutual
/-- The uses in the place `p` of what one of the names `xs` stands for: the text
of the index of each element, and `wholePack` for all of them. Its length is no
use of it. -/
def Place.packUses (xs : List Name) : Place → List String
  | .index (.var x) i => (if xs.contains x then [Print.exprText 0 i] else []) ++ Expr.packUses xs i
  | .index (.field (.var s) x) i =>
    (if xs.contains s!"{s}.{x}" then [Print.exprText 0 i] else []) ++ Expr.packUses xs i
  | .var x => namePackUses xs x
  | .field p _ | .transferred p => Place.packUses xs p
  | .index p i => Place.packUses xs p ++ Expr.packUses xs i
  | .deref _ e => Expr.packUses xs e

/-- The uses in the expression `e` of what one of the names `xs` stands for
(`Place.packUses`). -/
def Expr.packUses (xs : List Name) : Expr → List String
  | .place p | .transfer p | .copy p => Place.packUses xs p
  | .call f args =>
    let own := namePackUses xs f
    if f == "len" && args matches [.place (.var _)] then own else own ++ Expr.listPackUses xs args
  | .method (.var x) m args => if m == "__len__" then [] else
    namePackUses xs x ++ namePackUses xs m ++ Expr.listPackUses xs args
  | .method p _ args => Place.packUses xs p ++ Expr.listPackUses xs args
  | .unary _ x | .temp _ x | .withDrops x .. => Expr.packUses xs x
  | .binary _ x y => Expr.packUses xs x ++ Expr.packUses xs y
  | .list t es | .listInit t es => typePackUses xs t ++ Expr.listPackUses xs es
  | .callValue _ c args => Expr.packUses xs c ++ Expr.listPackUses xs args
  | _ => []

/-- The uses in the expressions `es` of what one of the names `xs` stands for
(`Place.packUses`). -/
def Expr.listPackUses (xs : List Name) : List Expr → List String
  | [] => []
  | e :: es => Expr.packUses xs e ++ Expr.listPackUses xs es
end

/-- The types and expressions of the statement `s` itself, not of its blocks. -/
def ownParts : Stmt → List Ty × List Expr
  | .decl _ t e => ([t], e.toList)
  | .refDecl _ e | .expr e | .discard e => ([], [e])
  | .assign p e => ([], [.place p, e])
  | .print es => ([], es)
  | .ifElse c .. | .whileLoop c _ => ([], [c])
  | .ret e => ([], e.toList)
  | _ => ([], [])

/-- The uses in the statement `s` itself of what one of the names `xs` stands for
(`Place.packUses`). -/
def ownPackUses (xs : List Name) (s : Stmt) : List String :=
  let (ts, es) := ownParts s
  ts.flatMap (typePackUses xs) ++ Expr.listPackUses xs es

mutual
/-- The statement `s` and those in its blocks. -/
def Stmt.within (s : Stmt) : List Stmt :=
  s :: match s with
    | .ifElse _ a b => Stmt.blockWithin a ++ Stmt.blockWithin b
    | .whileLoop _ body => Stmt.blockWithin body
    | _ => []

/-- The statements `ss` and those in their blocks. -/
def Stmt.blockWithin : List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.within s ++ Stmt.blockWithin ss
end

mutual
/-- Whether the expression `e` gives away all that one of the names `xs` stands for,
`g(*a^)`. -/
def Expr.givesPack (xs : List Name) : Expr → Bool
  | .transfer (.var x) => xs.contains x
  | .call _ args | .method _ _ args | .list _ args | .listInit _ args => Expr.listGivesPack xs args
  | .callValue _ c args => Expr.givesPack xs c || Expr.listGivesPack xs args
  | .unary _ x | .temp _ x | .withDrops x .. => Expr.givesPack xs x
  | .binary _ x y => Expr.givesPack xs x || Expr.givesPack xs y
  | _ => false

/-- Whether one of the expressions `es` gives away all that one of the names `xs`
stands for (`Expr.givesPack`). -/
def Expr.listGivesPack (xs : List Name) : List Expr → Bool
  | [] => false
  | e :: es => Expr.givesPack xs e || Expr.listGivesPack xs es
end

/-- The name that the statement `s` gives what one of the names `xs` stands for:
`ref b = a` and `var b = a^`. -/
def newPackName (xs : List Name) : Stmt → List Name
  | .refDecl y (.place (.var x)) | .decl y _ (some (.transfer (.var x))) => if xs.contains x then [y] else []
  | _ => []

/-- The texts of the indices at which the declarations `fds` use what the
type parameter `t` stands for, or their arguments of these types, each once. -/
def packIndices (t : Name) (fds : List FunDecl) : List String :=
  let texts := fds.flatMap fun fd =>
    let all := Stmt.blockWithin fd.body
    let given := [t, "Self." ++ t]
    let own := (fd.params.filter fun p => given.any fun x => p.ty == packTy x || packedTypes? p.ty == some x).map (bareName ·.name)
    let xs := all.foldl (fun xs s => newPackName xs s ++ xs) (given ++ own)
    typePackUses xs fd.result ++ fd.params.flatMap (typePackUses xs ·.ty) ++ all.flatMap (ownPackUses xs)
  (texts.filter (· != wholePack)).eraseDups

mutual
/-- The statement `s` with a use of all that `x`, one of the names `xs`, stands for
after it when it uses an element, or in both branches of an `if` whose condition
does. -/
def Stmt.withPackUses (x : Name) (xs : List Name) (s : Stmt) : List Stmt :=
  let used := !(ownPackUses xs s).isEmpty && !Expr.listGivesPack xs (ownParts s).2
  let all : List Stmt := if used then [.discard (.place (.var x))] else []
  match s with
  | .ifElse c a b =>
    let b := Stmt.blockWithPackUses x xs b
    [.ifElse c (all ++ Stmt.blockWithPackUses x xs a) (all ++ b)]
  | .whileLoop c body => .whileLoop c (Stmt.blockWithPackUses x xs body) :: all
  | .ret _ | .discard (.place (.var _)) | .discard (.transfer (.var _)) => [s]
  | s => if (newPackName xs s).isEmpty then s :: all else [s]

/-- The statements `ss` with a use of all that `x` stands for after each that uses
an element (`Stmt.withPackUses`). -/
def Stmt.blockWithPackUses (x : Name) (xs : List Name) : List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.withPackUses x xs s ++ Stmt.blockWithPackUses x (newPackName xs s ++ xs) ss
end

end MojoGrimoire.Comptime
