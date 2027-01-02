import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Check.PointerConvert

/-!
Declarations that shadow a variable of an enclosing block.

A block is a scope. A variable declared with `var` or bound with `ref` in a
nested block of an `if`, an `else`, a `while` or a `for`, may have the name of
a variable or a parameter of an enclosing block: it is a new variable, which
shadows the outer one from its declaration to the end of its block, as the
pinned nightly does (#1017). Before the declaration, its initializer included,
the name is the outer variable's, so `var x = x + 1` reads the outer `x`;
after the block it is the outer variable's again. The initializer can move the
outer value or, for a `ref`, make the inner name another reference to that
value.

This pass gives each such declaration a name of its own, `shadowName`,
and each use in its scope that name, after the types that a variable hides
are marked and before inference, so that no later pass sees a name that
denotes two variables: the checker keeps its rule that a declaration may
not reuse the name of a variable in scope, and elaboration its rule that a
name denotes one variable in its scope. A declaration in the block of the
variable it repeats, or at the top of a body with a parameter's name,
keeps that variable's name: it is the redefinition that the checker
rejects as `duplicate`, as the compiler does. A use of a name that a shadowing
variable hides is renamed wherever it stands: a place, a call of the
variable (#176), or the `print` statement, which is then a call of the
variable named `print`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The name of the `k`th shadowing declaration or loop counter of a
body, declared as `x`: no name of a program holds `$`, and
none of the other internal names (`overloadName`, `hiddenTy`) ends as
this one does. -/
def shadowName (x : Name) (k : Nat) : Name := x ++ "$shadow" ++ toString k

/-- The variables in scope in a body, a block's first: each declared name
with the name it stands under. -/
abbrev Scopes := List (List (Name × Name))

/-- The name that the variable `x` in scope stands under, if one is. -/
def Scopes.find? (sc : Scopes) (x : Name) : Option Name :=
  sc.findSome? fun block => block.lookup x

/-- The name under which a use of `x` stands: the innermost variable's of
that name, or `x` itself when none is in scope. -/
def Scopes.resolve (sc : Scopes) (x : Name) : Name := (sc.find? x).getD x

/-- Declares `x` in the innermost block of `sc`, the `k`th shadowing
declaration of the body unless it is the first, for which `fresh` makes a name: the
name it stands under,
the scopes after it and the next `k`. A name the block already declares
keeps that declaration's name, a redefinition, but the hidden variable of
each pattern is a new one (`isUnpacked`, `isHeldSequence`); one that only an
enclosing block declares takes a new one (`shadowName`). -/
def Scopes.declare (sc : Scopes) (k : Nat) (x : Name) (fresh : Name → Nat → Name) : Name × Scopes × Nat :=
  match sc with
  | [] => (x, [[(x, x)]], k)
  | block :: outer =>
    if isUnpacked x || isHeldSequence x then (fresh x k, ((x, fresh x k) :: block) :: outer, k + 1) else
    match block.lookup x, Scopes.find? outer x with
    | some n, _ => (n, ((x, n) :: block) :: outer, k)
    | none, some _ => (fresh x k, ((x, fresh x k) :: block) :: outer, k + 1)
    | none, none => (x, ((x, x) :: block) :: outer, k)

/-- The origin `o` of a pointer that does `k`, with each variable that it names under the name it stands
under in `sc`. -/
def Scopes.origin (sc : Scopes) (k : PointerKind) (o : PointerOrigin) : PointerKind × PointerOrigin :=
  (k, match o with
    | .parts ps => .parts (ps.map fun p => { p with root := sc.resolve p.root })
    | o => o)

mutual
/-- The type `t` with each variable that an origin in it names under the
name it stands under in `sc` (#1822), also in the brackets of a type of the library,
`Optional[Pointer[Int, origin_of(x)]]`. A function type names its own parameters. -/
def Scopes.originTy (sc : Scopes) : Ty → Ty
  | .list t => .list (Scopes.originTy sc t)
  | .array t n => .array (Scopes.originTy sc t) n
  | .listIter t k => match Check.mapOrigins sc.origin (.listIter .int k) with
    | .listIter _ k => .listIter (Scopes.originTy sc t) k
    | u => u
  | .fn ps r effect => if (appliedGeneric? r).isSome then .fn (Scopes.originParams sc ps) r effect else .fn ps r effect
  | t => Check.mapOrigins sc.origin t

/-- The arguments `ps` in the brackets of a type with their types as `Scopes.originTy` gives them. -/
def Scopes.originParams (sc : Scopes) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => .cons x c (Scopes.originTy sc t) (Scopes.originParams sc ps)
end

mutual
/-- The place `p` with each variable in it under the name it stands
under in `sc`. -/
def Place.unshadow (sc : Scopes) : Place → Place
  | .var x => .var (sc.resolve x)
  | .field p f => .field (Place.unshadow sc p) f
  | .index p i => .index (Place.unshadow sc p) (Expr.unshadow sc i)
  | .transferred p => .transferred (Place.unshadow sc p)
  | .deref x e => .deref x (Expr.unshadow sc e)

/-- The expression `e` with each variable in it under the name it stands
under in `sc`, the callee of a call too, which names a variable when one
in scope hides the function. -/
def Expr.unshadow (sc : Scopes) : Expr → Expr
  | .int n => .int n
  | .num x => .num x
  | .bool b => .bool b
  | .str s => .str s
  | .place p => .place (Place.unshadow sc p)
  | .transfer p => .transfer (Place.unshadow sc p)
  | .copy p => .copy (Place.unshadow sc p)
  | .call f args => .call (sc.resolve f) (Expr.listUnshadow sc args)
  | .funRef f => .funRef f
  | .callValue t c args => .callValue t (Expr.unshadow sc c) (Expr.listUnshadow sc args)
  | .method p m args => .method (Place.unshadow sc p) m (Expr.listUnshadow sc args)
  | .unary op a => .unary op (Expr.unshadow sc a)
  | .binary op a b => .binary op (Expr.unshadow sc a) (Expr.unshadow sc b)
  | .list t es => .list (sc.originTy t) (Expr.listUnshadow sc es)
  | .listInit u es => .listInit u (Expr.listUnshadow sc es)
  | .withDrops e pre early post =>
    .withDrops (Expr.unshadow sc e) (pre.map (Place.unshadow sc)) (early.map (Place.unshadow sc))
      (post.map (Place.unshadow sc))
  | .temp x e => .temp x (Expr.unshadow sc e)

/-- The expressions `es` with their variables renamed. -/
def Expr.listUnshadow (sc : Scopes) : List Expr → List Expr
  | [] => []
  | e :: es => Expr.unshadow sc e :: Expr.listUnshadow sc es
end

mutual
/-- The statement `st` where the variables `sc` are in scope, the `k`th
shadowing declaration of its body coming next, with its variables
renamed, and the scopes and the next `k` after it. A declaration's
initializer, and a `ref`'s target, see the scopes before it. `print` is
the call of the variable that a shadowing `print` stands for. The blocks
of `if`, `while` and `for` are scopes of their own. A counter always
gets a name of its own. Otherwise an owned variable of the same name
in a disjoint scope could schedule destruction of the counter (#1029). `fresh` makes
the new names. -/
def Stmt.unshadow (sc : Scopes) (k : Nat) (fresh : Name → Nat → Name) : Stmt → Stmt × Scopes × Nat
  | .pass => (.pass, sc, k)
  | .loopExit kind => (.loopExit kind, sc, k)
  | .decl "_" t init => (.decl "_" (sc.originTy t) (init.map (Expr.unshadow sc)), sc, k)
  | .decl x t init =>
    let (n, sc', k') := sc.declare k x fresh
    (.decl n (sc.originTy t) (init.map (Expr.unshadow sc)), sc', k')
  | .refDecl x e =>
    let (n, sc', k') := sc.declare k x fresh
    (.refDecl n (Expr.unshadow sc e), sc', k')
  | .assign p e => (.assign (Place.unshadow sc p) (Expr.unshadow sc e), sc, k)
  | .expr e => (.expr (Expr.unshadow sc e), sc, k)
  | .discard e => (.discard (Expr.unshadow sc e), sc, k)
  | .print args =>
    let args' := Expr.listUnshadow sc args
    let f := sc.resolve "print"
    (if f == "print" then .print args' else .expr (.call f args'), sc, k)
  | .ifElse c a b =>
    let (a', k₁) := Stmt.blockUnshadow ([] :: sc) k fresh a
    let (b', k₂) := Stmt.blockUnshadow ([] :: sc) k₁ fresh b
    (.ifElse (Expr.unshadow sc c) a' b', sc, k₂)
  | .whileLoop c@(.call f _) whole@(.decl x t none :: body) =>
    if (loopBinding? f).isNone then
      let (body', k') := Stmt.blockUnshadow ([] :: sc) k fresh whole
      (.whileLoop (Expr.unshadow sc c) body', sc, k')
    else
    let (y, inner, k) := if x == "_" then (x, [], k) else
      let y := fresh x k
      (y, [(x, y)], k + 1)
    let (body', k') := Stmt.blockUnshadow (inner :: sc) k fresh body
    (.whileLoop (Expr.unshadow sc c) (.decl y t none :: body'), sc, k')
  | .whileLoop c body =>
    let (body', k') := Stmt.blockUnshadow ([] :: sc) k fresh body
    (.whileLoop (Expr.unshadow sc c) body', sc, k')
  | .ret value => (.ret (value.map (Expr.unshadow sc)), sc, k)
  | .drop p => (.drop (Place.unshadow sc p), sc, k)
  | .dropIfPresent p => (.dropIfPresent (Place.unshadow sc p), sc, k)

/-- The statements `b` with their variables renamed, each where the
variables declared before it are in scope too, and the next `k` after
them. -/
def Stmt.blockUnshadow (sc : Scopes) (k : Nat) (fresh : Name → Nat → Name) : List Stmt → List Stmt × Nat
  | [] => ([], k)
  | st :: rest =>
    let (st', sc', k') := Stmt.unshadow sc k fresh st
    let (rest', k'') := Stmt.blockUnshadow sc' k' fresh rest
    (st' :: rest', k'')
end

/-- The body `body` with its variables renamed, where the parameters
`params` are in scope in its top block. -/
def bodyUnshadow (params : List Name) (body : List Stmt) : List Stmt :=
  (Stmt.blockUnshadow [params.map fun x => (x, x)] 0 shadowName body).1

/-- The function `fd` with its body's variables renamed. -/
def FunDecl.unshadow (fd : FunDecl) : FunDecl :=
  { fd with body := bodyUnshadow (fd.params.map (·.name)) fd.body }

/-- The program `prog` with each declaration that shadows a variable of an
enclosing block under a name of its own, in its functions and in the
methods, initializers and destructor of each struct, whose destructor body
has `self` in scope. -/
def unshadow (prog : Program) : Program :=
  { prog with
    structs := prog.structs.map fun sd =>
      { sd with init := sd.init.map FunDecl.unshadow,
                replacedInits := sd.replacedInits.map FunDecl.unshadow,
                deinit := sd.deinit.map (bodyUnshadow ["self"]),
                methods := sd.methods.map FunDecl.unshadow }
    funs := prog.funs.map FunDecl.unshadow }

end MojoGrimoire.Parse
