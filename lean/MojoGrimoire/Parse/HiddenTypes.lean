import MojoGrimoire.Parse.Dispatch

/-!
Types whose name a variable hides.

Inside its scope, a variable or a parameter hides a type of its name, as it
hides a function in a call (#176), so the compiler rejects the name in a type:
"cannot use a dynamic value in type specification" for a whole type, and
"cannot use a dynamic value in a parameter list" inside `List[…]` or
`Array[…]`, as the pinned nightly does. The hidden name is `Int`, `Bool`, a
struct of the program, or any other name, which no struct declares. This pass
marks each such name with `hiddenTy` in the types that the program writes,
before `Self` is resolved and before inference, which writes types that the
program does not, and the checker rejects the mark as `valueAsType` (#193).

A parameter hides the types of the parameters after it and the
function's result, and a variable declared with `var` or bound with `ref`
the types after its declaration in its block, not its own. Within a function
type each named parameter hides its name in
the later types and result of just that function type (#1410). A field
hides nothing. An application of `List` or `Array` hidden by a variable
is a subscript (#232). Its error depends on the type of the variable,
so `collectionType` handles it when that type is known. A local bound
with `ref` instead gives a dynamic value in an annotation. Neither
`None`, which no variable may be named, nor `Self` is marked.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The innermost variable named `x`, including a declaration that
`unshadow` renamed in a nested block. -/
def TyEnv.sourceVar (env : TyEnv) (x : Name) : Option (Name × Ty) :=
  env.vars.find? fun v => bindsSourceName x v.1

/-- Resolve an application of a collection name. Keep the written
type or its error, and the type of the value supplied as an index
to an enclosing subscript. A receiver without a getter fails before
the index. Otherwise an unknown index comes first. -/
def TyEnv.collectionIndex (prog : Program) (env : TyEnv) (x : Name)
    (arg : Ty × Option Ty) (expression : Bool) : Ty × Option Ty := Id.run do
  let (u, index) := arg
  let mark := fun name => (hiddenTy name, none)
  let some (name, receiver) := env.sourceVar x | return (u, none)
  if !expression && env.localRefs.contains name then return mark x
  let getter := declaredMethod prog (some receiver) "__getitem__"
  match receiver with
  | .bool => return mark "$indexBool"
  | .noneType => return mark "$indexNone"
  | .struct s =>
    unless (rangeType? receiver).isSome || hasMethod prog receiver "__getitem__" do
      if hasMethod prog receiver "__setitem__" then return mark ("$setterOnly:" ++ s)
      return mark ("$indexStruct:" ++ s)
  | _ => pure ()
  if index.isNone && (typeNameError prog u).isSome then return (u, none)
  if let some t := index then
    if x == "List" then
      let expected := (getter.bind fun g => otherParam g.2).map (·.ty)
      if t != expected.getD .int then
        return mark (if receiver matches .list _ | .array .. then "$indexList" else "$indexType")
      if expression then
        let result := (getter.map fun g => g.2.result) <|> env.indexResult (some receiver)
        return (hiddenTy "$callInt", result)
      return (u, none)
  match receiver with
  | .list _ => return mark "$indexList"
  | .array .. => return mark (if index.isSome then "$indexList" else "$indexArray")
  | _ => return mark (if x == "Array" then "$indexPair" else "$indexType")

mutual
/-- Resolve written types from the inside out. In a subscript on
a value a nested application can supply its index, as `List[i]` does
in `Array[List[i], n]`. A collection type still expects a type. -/
def TyEnv.collectionUse (prog : Program) (env : TyEnv) (expression : Bool) : Ty → Ty × Option Ty
  | .list t =>
    let nested := expression && (env.sourceVar "List").isSome
    let (u, value) := env.collectionIndex prog "List" (env.collectionUse prog nested t) expression
    (.list u, value)
  | .array t n =>
    let nested := expression && (env.sourceVar "Array").isSome
    let (u, value) := env.collectionIndex prog "Array" (env.collectionUse prog nested t) expression
    (.array u n, value)
  | .fn ps r raises =>
    let (ps, inner) := env.collectionParams prog ps
    (.fn ps (inner.collectionUse prog false r).1 raises, none)
  | t => (t, (t.hidden.bind env.sourceVar).map Prod.snd)

/-- Resolve each type before adding its name to the scope in which
`List` or `Array` can denote a value. The final scope is for the result. -/
def TyEnv.collectionParams (prog : Program) (env : TyEnv) : FnParams → FnParams × TyEnv
  | .nil => (.nil, env)
  | .cons x c t ps =>
    let t := (env.collectionUse prog false t).1
    let inner := x.elim env fun name => env.push name t
    let (ps, result) := inner.collectionParams prog ps
    (.cons x c t ps, result)
end

/-- At the outermost application only its type or diagnostic is needed. -/
def TyEnv.collectionType (prog : Program) (env : TyEnv) (expression : Bool) (t : Ty) : Ty :=
  (env.collectionUse prog expression t).1

/-- Resolve a signature's collection names using only preceding
parameters, including every parameter for the result. -/
def FunDecl.collectionTypes (prog : Program) (fd : FunDecl) : FunDecl :=
  let start : List Param × TyEnv := ([], { vars := [], resolved := [] })
  let (params, env) := fd.params.foldl (init := start) fun (ps, env) p =>
    let t := env.collectionType prog false p.ty
    ({ p with ty := t } :: ps, env.push p.name t)
  { fd with params := params.reverse, result := env.collectionType prog false fd.result }

mutual
/-- The type `t` where the variables `vs` are in scope, with each name in
it that one of them has marked as hidden. -/
def Ty.markHidden (vs : List Name) : Ty → Ty
  | .int => if vs.contains "Int" then hiddenTy "Int" else .int
  | .bool => if vs.contains "Bool" then hiddenTy "Bool" else .bool
  | .struct s => if s != "Self" && vs.contains s then hiddenTy s else .struct s
  | .list t => .list (Ty.markHidden vs t)
  | .array t n => .array (Ty.markHidden vs t) n
  | .fn ps r raises =>
    let (ps, inner) := FnParams.markHidden vs ps
    .fn ps (Ty.markHidden inner r) raises
  | t => t

/-- The parameters `ps` of a function type with the names in their types
marked, and the names in scope for the result. A name enters scope
after its own type, and an unnamed parameter binds nothing. -/
def FnParams.markHidden (vs : List Name) : FnParams → FnParams × List Name
  | .nil => (.nil, vs)
  | .cons x c t ps =>
    let (ps, inner) := FnParams.markHidden (x.toList ++ vs) ps
    (.cons x c (Ty.markHidden vs t) ps, inner)
end

mutual
/-- The place `p` with the types in its indices marked. -/
def Place.markHidden (vs : List Name) : Place → Place
  | .var x => .var x
  | .field p f => .field (Place.markHidden vs p) f
  | .index p i => .index (Place.markHidden vs p) (Expr.markHidden vs i)
  | .transferred p => .transferred (Place.markHidden vs p)
  | .deref x e => .deref x (Expr.markHidden vs e)

/-- The expression `e` with the types of `List[u]()` and `List[u](…)`
marked, wherever they stand in it. A literal's type is left for
inference, which no variable hides. -/
def Expr.markHidden (vs : List Name) : Expr → Expr
  | .place p => .place (Place.markHidden vs p)
  | .transfer p => .transfer (Place.markHidden vs p)
  | .copy p => .copy (Place.markHidden vs p)
  | .call f args => .call f (Expr.listMarkHidden vs args)
  | .method p m args => .method (Place.markHidden vs p) m (Expr.listMarkHidden vs args)
  | .unary op a => .unary op (Expr.markHidden vs a)
  | .binary op a b => .binary op (Expr.markHidden vs a) (Expr.markHidden vs b)
  | .list t es => .list (Ty.markHidden vs t) (Expr.listMarkHidden vs es)
  | .listInit u es => .listInit (Ty.markHidden vs u) (Expr.listMarkHidden vs es)
  | .callValue t c args =>
    .callValue (Ty.markHidden vs t) (Expr.markHidden vs c) (Expr.listMarkHidden vs args)
  | .withDrops e pre early post => .withDrops (Expr.markHidden vs e) pre early post
  | e => e

/-- The expressions `es` with their types marked. -/
def Expr.listMarkHidden (vs : List Name) : List Expr → List Expr
  | [] => []
  | e :: es => Expr.markHidden vs e :: Expr.listMarkHidden vs es
end

mutual
/-- The statement `st` with its types marked, and the variables in scope
after it. The typed discard `_: T = e` puts no `_` in scope (#401). -/
def Stmt.markHidden (vs : List Name) : Stmt → Stmt × List Name
  | .decl x t init =>
    (.decl x (Ty.markHidden vs t) (init.map (Expr.markHidden vs)), if x == "_" then vs else x :: vs)
  | .refDecl x e => (.refDecl x (Expr.markHidden vs e), x :: vs)
  | .assign p e => (.assign (Place.markHidden vs p) (Expr.markHidden vs e), vs)
  | .expr e => (.expr (Expr.markHidden vs e), vs)
  | .discard e => (.discard (Expr.markHidden vs e), vs)
  | .print args => (.print (Expr.listMarkHidden vs args), vs)
  | .ifElse c a b =>
    (.ifElse (Expr.markHidden vs c) (Stmt.blockMarkHidden vs a) (Stmt.blockMarkHidden vs b), vs)
  | .whileLoop c body => (.whileLoop (Expr.markHidden vs c) (Stmt.blockMarkHidden vs body), vs)
  | .ret value => (.ret (value.map (Expr.markHidden vs)), vs)
  | st => (st, vs)

/-- The statements `b` with their types marked, each where the variables
declared before it in the block are in scope too. -/
def Stmt.blockMarkHidden (vs : List Name) : List Stmt → List Stmt
  | [] => []
  | st :: rest =>
    let (st', vs') := Stmt.markHidden vs st
    st' :: Stmt.blockMarkHidden vs' rest
end

/-- The parameters `ps` with their types marked, each where the
parameters `vs` before it are in scope. -/
def Param.listMarkHidden (vs : List Name) : List Param → List Param
  | [] => []
  | p :: ps => { p with ty := Ty.markHidden vs p.ty } :: Param.listMarkHidden (p.name :: vs) ps

/-- The function `fd` with the types of its parameters, its result and its
body marked: every parameter is in scope in its result and its body. -/
def FunDecl.markHidden (fd : FunDecl) : FunDecl :=
  let vs := fd.params.map (·.name)
  { fd with params := Param.listMarkHidden [] fd.params,
            result := Ty.markHidden vs fd.result,
            body := Stmt.blockMarkHidden vs fd.body }

/-- The program `prog` with the types that a variable hides marked, in
its functions and struct members. Fields start with no variables in
scope, but their function types can bind names of their own. -/
def markHidden (prog : Program) : Program :=
  { prog with
    structs := prog.structs.map fun sd =>
      let env : TyEnv := { vars := [], resolved := [] }
      { sd with fields := sd.fields.map fun (x, t) =>
                  (x, env.collectionType prog false (Ty.markHidden [] t)),
                replacedInits := sd.replacedInits.map fun fd =>
                  FunDecl.collectionTypes prog (FunDecl.markHidden fd),
                init := sd.init.map FunDecl.markHidden,
                deinit := sd.deinit.map (Stmt.blockMarkHidden ["self"]),
                methods := sd.methods.map FunDecl.markHidden }
    funs := prog.funs.map FunDecl.markHidden }

end MojoGrimoire.Parse
