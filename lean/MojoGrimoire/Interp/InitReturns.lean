import MojoGrimoire.Core.Program

/-!
What `return e` does in an initializer: it gives `self` the value of `e`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

mutual
/-- Whether the place `p` reads the variable `x`, along its path or in an
index. -/
def placeReads (x : Name) : Place → Bool
  | .var y => y == x
  | .field p _ | .transferred p => placeReads x p
  | .index p i => placeReads x p || exprReads x i
  | .deref _ e => exprReads x e

/-- Whether the expression `e` reads the variable `x` anywhere: a place
of it, a receiver, or an index. -/
def exprReads (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => placeReads x p
  | .call _ args | .list _ args | .listInit _ args => args.any (exprReads x)
  | .method q _ args => placeReads x q || args.any (exprReads x)
  | .unary _ a | .temp _ a => exprReads x a
  | .binary _ a b => exprReads x a || exprReads x b
  | .withDrops a _ _ _ => exprReads x a
  | .callValue _ c args => exprReads x c || args.any (exprReads x)
end

/-- Whether the expression `e` reads one of the variables `xs`. -/
def readsAny (xs : List Name) (e : Expr) : Bool := xs.any fun x => exprReads x e

/-- Whether the expression `e` of a `ref` binding in an initializer may
read `self`: it reads `self`, or a reference already bound to it. Such a
binding aliases `self`, so a later use of it reads `self`. -/
def aliasesSelf (aliases : List Name) (e : Expr) : Bool :=
  exprReads "self" e || readsAny aliases e

/-- The aliases of `self` after the `ref` binding `x = e`, which adds `x`
when `e` may read `self`. -/
def withAlias (aliases : List Name) (x : Name) (e : Expr) : List Name :=
  if aliasesSelf aliases e then x :: aliases else aliases

/-- The statements that give `self` the value of the returned expression of
an initializer. When the expression reads `self`, directly or through a
reference bound to it, it is evaluated first, into a temporary, so that it
sees the old `self` as the compiler does; then the old `self`, if it holds
a value, dies, and the value becomes `self`. Otherwise the old `self` dies
first, as the pin records. -/
def initStore (reads : Bool) (e : Expr) : List Stmt :=
  if reads then
    [.decl "%init" .unknown (some e), .dropIfPresent (.var "self"),
     .assign (.var "self") (.transfer (.var "%init"))]
  else
    [.dropIfPresent (.var "self"), .assign (.var "self") e]

/-- The block `b` with each `return e` made the initialization of `self`
that it is (#437): `initStore` of whether `e` reads `self`, through the
`ref` bindings in scope `aliases` that alias it, then a bare `return`. -/
def initBody (aliases : List Name) : List Stmt → List Stmt
  | [] => []
  | .ret (some e) :: rest =>
    initStore (aliasesSelf aliases e) e ++ .ret none :: initBody aliases rest
  | .refDecl x e :: rest => .refDecl x e :: initBody (withAlias aliases x e) rest
  | .ifElse c a b :: rest =>
    .ifElse c (initBody aliases a) (initBody aliases b) :: initBody aliases rest
  | .whileLoop c body :: rest => .whileLoop c (initBody aliases body) :: initBody aliases rest
  | s :: rest => s :: initBody aliases rest

/-- The initializer `fd`, its body run by `initBody`: the checker accepts a
`return e` there only when it initializes the struct's type, so the
assignment stores it. -/
def initReturns (fd : FunDecl) : FunDecl := { fd with body := initBody [] fd.body }

end MojoGrimoire.Interp
