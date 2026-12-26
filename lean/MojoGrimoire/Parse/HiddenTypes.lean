import MojoGrimoire.Parse.IndexOperand
import MojoGrimoire.Parse.WrittenIndex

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

/-- Resolve an application of a collection name. Keep the written
type or its error, and the type of the value supplied as an index
to an enclosing subscript. A receiver without a getter fails before
the index. Otherwise an unknown index comes first. A String receiver
then rejects an integer position as ambiguous and any other index as
no overload. -/
def TyEnv.collectionIndex (prog : Program) (env : TyEnv) (x : Name)
    (arg : Ty × Option Ty) (expression : Bool) : Ty × Option Ty := Id.run do
  let (u, index) := arg
  let mark := fun name => (hiddenTy name, none)
  let some (name, receiver) := env.sourceVar x | return (u, none)
  if !expression && env.localRefs.contains name then return mark x
  match receiver with
  | .bool => return mark "$indexBool"
  | .noneType => return mark "$indexNone"
  | .struct s =>
    unless (rangeType? receiver).isSome || hasMethod prog receiver "__getitem__" do
      if hasMethod prog receiver "__setitem__" then return mark ("$setterOnly:" ++ s)
      return mark ("$indexStruct:" ++ s)
  | _ => pure ()
  let getter := declaredMethod prog (some receiver) "__getitem__"
  if let some (s, fd) := getter then
    if let .error err := methodResolution prog env.resolved s fd then
      return (indexErrorType err, none)
  let written := writtenIndex u
  let (u, index) ← if let some (e, owner) := written then
    match env.indexOperand prog owner (if expression then none else some x) e with
    | .error err => return (indexErrorType err, none)
    | .ok (.typeValue t) => pure (t, none)
    | .ok (.value t _) => pure (indexErrorType (.valueAsType x), some t)
  else pure (u, index)
  if index.isNone && (typeNameError prog u).isSome then return (u, none)
  if receiver == .string then
    return mark (if x == "List" && index == some .int then "$indexString" else "$indexList")
  if let some t := index then
    if x == "List" then
      if let some (s, fd) := getter then
        let source := (written.map fun e => env.indexArgument e.1) <|>
          ((arg.1.hidden.bind env.sourceVar).map fun (n, _) => .place (.var n))
        match env.indexMethod prog (methodCallee s fd.name) fd (.place (.var name))
            [(source, t)] with
        | .error err => return (indexErrorType err, none)
        | .ok result => return if expression then (hiddenTy "$callInt", some result) else (u, none)
      if t != .int then
        return mark (if receiver matches .list _ | .array .. then "$indexList" else "$indexType")
      if expression then
        return (hiddenTy "$callInt", env.indexResult (some receiver))
      return (u, none)
  match receiver with
  | .list _ => return mark "$indexList"
  | .array .. => return mark (if index.isSome then "$indexList" else "$indexArray")
  | _ => return mark (if x == "Array" then "$indexPair" else "$indexType")

/-- A parameter in a function signature hides an outer binding of
the same name. Only a read or a reference parameter is fixed. -/
def TyEnv.collectionParam (env : TyEnv) (x : Name) (c : Conv) (t : Ty) : TyEnv :=
  let fixed := env.fixed.filter (· != x)
  { env.push x t with
    localRefs := env.localRefs.filter (· != x)
    fixed := if c == .read || c == .ref then x :: fixed else fixed }

/-- The interpretation of a collection application at its own position
in a signature. Keep the written operand alongside its resolved type or
index so that an unresolved outer application preserves it whole. -/
abbrev CollectionLookup := Ty → TyEnv → Name → Ty × Option Ty → Bool → Ty × Option Ty

mutual
/-- Resolve written types from the inside out. In a subscript on
a value a nested application can supply its index, as `List[i]` does
in `Array[List[i], n]`. A collection type still expects a type. -/
def TyEnv.collectionUse (lookup : CollectionLookup) (env : TyEnv) (expression : Bool) : Ty → Ty × Option Ty
  | .list t =>
    let nested := expression && (env.sourceVar "List").isSome
    let (u, value) := lookup t env "List" (env.collectionUse lookup nested t) expression
    (.list u, value)
  | .array t n =>
    let nested := expression && (env.sourceVar "Array").isSome
    let (u, value) := lookup t env "Array" (env.collectionUse lookup nested t) expression
    (.array u n, value)
  | .fn ps r effect =>
    if isIndexInvalid ps effect then (.fn ps r effect, none)
    else
      let (ps, inner) := env.collectionParams lookup ps
      (.fn ps (inner.collectionUse lookup false r).1 effect, none)
  | t => (t, (t.hidden.bind env.sourceVar).map Prod.snd)

/-- Resolve each type before adding its name to the scope in which
`List` or `Array` can denote a value. The final scope is for the result. -/
def TyEnv.collectionParams (lookup : CollectionLookup) (env : TyEnv) : FnParams → FnParams × TyEnv
  | .nil => (.nil, env)
  | .cons x c t ps =>
    let t := (env.collectionUse lookup false t).1
    let inner := (typeParamName? x).elim env fun name => env.collectionParam name c t
    let (ps, result) := inner.collectionParams lookup ps
    (.cons x c t ps, result)
end

/-- At the outermost application only its type or diagnostic is needed. -/
def TyEnv.collectionType (prog : Program) (env : TyEnv) (expression : Bool) (t : Ty) : Ty :=
  (env.collectionUse (fun _ => TyEnv.collectionIndex prog) expression t).1

/-- Parameter order is decided for the whole written type before its
names or subscripts. Retain the offending type as the error payload. -/
def TyEnv.signatureType (lookup : CollectionLookup) (env : TyEnv) (t : Ty) : Ty :=
  if badParamOrder t then t else (env.collectionUse lookup false t).1

/-- Resolve a signature's collection names using only preceding
parameters, including every parameter for the result. -/
def FunDecl.lookupCollections (lookup : CollectionLookup) (fd : FunDecl) : FunDecl :=
  let start : List Param × TyEnv := ([], { vars := [], resolved := [] })
  let (params, env) := fd.params.foldl (init := start) fun (ps, env) p =>
    let t := env.signatureType lookup p.ty
    ({ p with ty := t } :: ps, env.collectionParam p.name p.conv t)
  { fd with params := params.reverse, result := env.signatureType lookup fd.result
            raises := fd.raises.map (env.signatureType lookup) }

/-- In the completed declarations each lookup has the ordinary
subscript or collection meaning. -/
def FunDecl.collectionTypes (prog : Program) : FunDecl → FunDecl :=
  FunDecl.lookupCollections (fun _ => TyEnv.collectionIndex prog)

mutual
/-- The type `t` where the variables `vs` are in scope, with each name in
it that one of them has marked as hidden. -/
def Ty.markHidden (vs : List Name) : Ty → Ty
  | .num t => if vs.contains t.name then hiddenTy t.name else .num t
  | .bool => if vs.contains "Bool" then hiddenTy "Bool" else .bool
  | .string => if vs.contains "String" then hiddenTy "String" else .string
  | .struct s => if s != "Self" && vs.contains s then hiddenTy s else .struct s
  | .list t => .list (Ty.markHidden vs t)
  | .array t n => .array (Ty.markHidden vs t) n
  | .fn ps r effect =>
    let (ps, inner) := FnParams.markHidden vs ps
    .fn ps (Ty.markHidden inner r) effect
  | t => t

/-- The parameters `ps` of a function type with the names in their types
marked, and the names in scope for the result. A name enters scope
after its own type, and an unnamed parameter binds nothing. -/
def FnParams.markHidden (vs : List Name) : FnParams → FnParams × List Name
  | .nil => (.nil, vs)
  | .cons x c t ps =>
    let (ps, inner) := FnParams.markHidden ((typeParamName? x).toList ++ vs) ps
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
after it. The typed discard `_: T = e` puts no `_` in scope (#401).
A variable whose name a handler gives as its type is no type, and the handler
names the error so (#1918). -/
def Stmt.markHidden (vs : List Name) : Stmt → Stmt × List Name
  | .decl x t init =>
    (.decl x (Ty.markHidden vs t) (init.map (Expr.markHidden vs)), if x == "_" then vs else x :: vs)
  | .refDecl x e => (.refDecl x (Expr.markHidden vs e), x :: vs)
  | .assign p e => (.assign (Place.markHidden vs p) (Expr.markHidden vs e), vs)
  | .expr e => (.expr (Expr.markHidden vs e), vs)
  | .discard e => (.discard (Expr.markHidden vs e), vs)
  | .print args => (.print (Expr.listMarkHidden vs args), vs)
  | .ifElse (.call "$except" [.list t []]) a b =>
    let named := a.head?.any (· matches .decl _ _ (some (.call "$caught" [])))
    let t := Ty.markHidden vs t
    let a := Stmt.blockMarkHidden vs a
    let b := Stmt.blockMarkHidden vs b
    match if named then none else t.hidden with
    | some x => (.ifElse (.call exceptCall []) (.decl x .unknown (some (.call caughtCall [])) :: a) b, vs)
    | none => (.ifElse (.call exceptCall [typeOperand t]) a b, vs)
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
            result := Ty.markHidden vs fd.result, raises := fd.raises.map (Ty.markHidden vs),
            body := Stmt.blockMarkHidden vs fd.body }

/-- All the member types on which another signature can depend.
Method bodies do not enter into these dependencies. -/
def StructDecl.signatureTypes (sd : StructDecl) : List Ty :=
  let types (fd : FunDecl) := fd.result :: fd.error :: fd.params.map (·.ty)
  sd.fields.map Prod.snd ++ (sd.methods ++ sd.init.toList ++ sd.replacedInits).flatMap types

/-- Fields start with no variables in scope, but their function
types can bind names of their own. Each method likewise introduces
its own parameters. -/
def StructDecl.collectionTypes (lookup : CollectionLookup) (sd : StructDecl) : StructDecl :=
  let env : TyEnv := { vars := [], resolved := [] }
  let resolve := FunDecl.lookupCollections lookup
  { sd with fields := sd.fields.map fun (x, t) => (x, env.signatureType lookup t),
            methods := sd.methods.map resolve,
            init := sd.init.map resolve,
            replacedInits := sd.replacedInits.map resolve }

/-- A subscript in a member type can itself require another member's
signature. Leave its meaning open in the initial view. In particular
a raw operand spelling is never another member's type name.

Read each written type against the same declarations in a round.
Each round reaches one more link of a chain, bounded by the number of
member types for a nonrepeating chain. An unresolved cycle keeps its
original spelling. The private pending name never becomes a source
diagnostic or determines a winner by the parity of that bound. -/
def resolveCollections (raw : Program) : Program := Id.run do
  let written := raw.structs.flatMap StructDecl.signatureTypes
  unless written.any (· matches .fn .. | .list _ | .array ..) do return raw
  let read (lookup : CollectionLookup) :=
    { raw with structs := raw.structs.map (StructDecl.collectionTypes lookup) }
  let pending := indexErrorType (.valueAsType "$pending")
  let mut view := read fun _ env x arg _ =>
    if (env.sourceVar x).isSome then (pending, none) else arg
  let mut current := view.structs.flatMap StructDecl.signatureTypes
  if current == written then return raw
  for _ in [:written.length] do
    let next := read (fun _ => TyEnv.collectionIndex view)
    let types := next.structs.flatMap StructDecl.signatureTypes
    if types == current then break
    view := next
    current := types
  return read fun original env x arg expression =>
    let result := env.collectionIndex view x arg expression
    if result.1 == pending then (original, none) else result

/-- The function `fd` of the program `prog` with its hidden names marked
(`FunDecl.markHidden`), and the others of `lateNames` bound. -/
def FunDecl.markNames (prog : Program) (fd : FunDecl) : FunDecl :=
  let marked := FunDecl.markHidden fd
  if (FunDecl.hidesLate fd).isEmpty then marked else FunDecl.bindNames prog marked

/-- Mark each hidden name before resolving `Self` in the signature
of its declaring struct. All members then agree on the type of the
receiver, even when a field mentions a method declared later. -/
def markHidden (prog : Program) : Program :=
  resolveCollections { prog with
    structs := prog.structs.map fun sd =>
      let mark := fun fd => FunDecl.withSelfSignature sd.name (FunDecl.markNames prog fd)
      { sd with fields := sd.fields.map fun (x, t) => (x, Ty.withSelf sd.name (Ty.markHidden [] t)),
                replacedInits := sd.replacedInits.map mark,
                init := sd.init.map mark,
                deinit := sd.deinit.map (Stmt.blockMarkHidden ["self"]),
                methods := sd.methods.map mark }
    funs := prog.funs.map (FunDecl.markNames prog) }

end MojoGrimoire.Parse
