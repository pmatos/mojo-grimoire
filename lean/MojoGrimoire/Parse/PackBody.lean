import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Parse.CallShapes
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Initializers
import MojoGrimoire.Parse.LateLiterals
import MojoGrimoire.Parse.Representation

/-!
The body of a function with a parameter `*xs`, in the copy of the function that
takes a given number of arguments (`MojoGrimoire.Parse.withPacks`, #1917).

There `xs` is a reference to all the arguments as one array. The array type
allows more than `*xs` does, so each use of `xs` that the language allows is
kept or rewritten here: an element, the length, a loop, its text, and `*xs` in
a call. In any other `xs` is a value of a type of its own, `VariadicList`, which
has no methods and cannot be copied.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A declaration with a parameter `*xs`: the struct it is a member of, if any,
the name that its copies are made from, the number of the initializer if it is
one, and its type parameters. -/
structure PackDecl where
  owner : Option Name
  fd : FunDecl
  generics : List (Name × List Name) := []
  /-- Whether its first parameter is a receiver. -/
  receiver : Bool := false
  /-- Whether the arguments for `*xs` can be written. -/
  writable : Bool := false

/-- The name that calls of `d` have: that of the struct for an initializer. -/
def PackDecl.called (d : PackDecl) : Name :=
  if initName d.fd.name then d.owner.getD "" else baseName ((d.fd.name.splitOn keywordsMark).headD "")

/-- The number of parameters before `*xs`. -/
def PackDecl.before (d : PackDecl) : Nat :=
  (d.fd.params.takeWhile fun p => (packOf? p.name).isNone).countP (·.conv != .out)

/-- The parameter `*xs`. -/
def PackDecl.pack (d : PackDecl) : Option Param := d.fd.params.find? fun p => (packOf? p.name).isSome

/-- Whether `n` arguments by position may be before those for `*xs`. A method's
receiver may be an argument or not. -/
def PackDecl.takes (d : PackDecl) (n : Nat) : Bool :=
  n == d.before || d.owner.isSome && n + 1 == d.before

/-- The type of `xs` as a value, which has no methods and is not copied. -/
def packStruct : StructDecl :=
  { name := packTypeName, fields := [], copying := .none, fieldwiseInit := true, init := none, deinit := none,
    methods := [] }

/-- The function that gives a value of the type `packStruct`. -/
def packValue : FunDecl :=
  { name := "$pack", params := [], result := .struct packStruct.name
    body := [.ret (some (.call packStruct.name []))] }

/-- A function that moves a value of the type `packStruct` out of a place that is
only read, as a program does that moves out of `xs`. -/
def packPlace : FunDecl :=
  { name := "$borrowed", params := [⟨.read, "v", .struct packStruct.name⟩], result := .int
    body := [.discard (.transfer (.var "v")), .ret (some (.int 0))] }

/-- The function that gives the index `i` of an element of `xs`, which is an
`Int`, while an array has other indices too. -/
def packIndex : FunDecl :=
  { name := "$index", params := [⟨.read, "idx", .int⟩], result := .int, body := [.ret (some (.place (.var "idx")))] }

/-- The argument `e` as what a call unpacks, `*e`. -/
def unpacked? : Expr → Option Expr
  | .call g [e] => if g == unpackCall then some e else none
  | _ => none

/-- Whether a call of `f` chooses among several declarations, as a construction
does: every type has initializers. -/
def severalOf (prog : Program) (f : Name) : Bool :=
  let declared := prog.funs.countP (baseName ·.name == f)
  declared > 1 || declared == 0 && ((findStruct prog f).isSome || preludeTypes.contains f || (libraryFunction f).length > 1)

/-- What stands for the arguments `args` of a call of `f` that cannot take the `*e` among
them: no declaration fits when `f` has several. The arguments have their own errors first. -/
def misusedUnpack (prog : Program) (f : Name) (args : List Expr) : Expr :=
  let values := args.map fun e => (unpacked? e).getD (splitKeyword e).2
  .call (if severalOf prog f then noMatchName f else misboundCallee .unpack) values

/-- What a call of the name `f` calls, `__call__` for the value of a variable, which is what the
program does not declare. -/
def calledIn (prog : Program) (ds : List PackDecl) (f : Name) : Name :=
  if prog.funs.any (baseName ·.name == calledName f) || (findStruct prog f).isSome ||
    ds.any (·.called == calledName f) then calledName f else "__call__"

/-- The declarations of `ds` that can take the arguments `args` of a call of `f`, where the one
at `i` is `*e`. -/
def unpackFits (prog : Program) (ds : List PackDecl) (f : Name) (args : List Expr) (i : Nat) : List PackDecl :=
  let place (es : List Expr) := es.countP fun e => (splitKeyword e).1.isNone
  ds.filter fun d => d.called == calledIn prog ds f && d.takes (place (args.take i)) && place (args.drop (i + 1)) == 0

/-- The arguments `args` of a call of `f`, one of which may be `*e`. Only a call
of one of `ds`, the declarations that take any number of arguments, can have
it, and it gives all of them. `spread` gives them for a parameter `*ys` and `e`,
if they have what the parameter needs, and otherwise `other` stands for them. -/
def unpackIn (prog : Program) (ds : List PackDecl) (other : Expr → Expr) (f : Name) (args : List Expr) (spread : PackDecl → Expr → Option (List Expr)) :
    List Expr :=
  match args.findIdx? fun e => (unpacked? e).isSome with
  | none => args
  | some i =>
    let fits := unpackFits prog ds f args i
    if fits.isEmpty then [misusedUnpack prog (calledName f) args] else
      let given (e : Expr) : List Expr := (fits.findSome? (spread · e)).getD [other e]
      args.flatMap fun e => ((unpacked? e).map given).getD [e]

/-- The callee that names the copy of `d` for `n` arguments. An initializer's has the name
of the struct. -/
def PackDecl.copyCallee (prog : Program) (d : PackDecl) (n : Nat) : Name :=
  match d.owner.bind (findStruct prog), initName d.fd.name with
  | some sd, true => initCopy sd sd.name ((overloadIndex d.fd.name).getD 0) n
  | _, _ => packCopy d.fd.name n

/-- Whether a declaration that takes a fixed number of arguments has the name with which `d` is called.
What a method belongs to is not known where it is called, so only one struct may
have methods of the name. -/
def PackDecl.besideFixed (prog : Program) (ds : List PackDecl) (d : PackDecl) : Bool :=
  let named (fd : FunDecl) : Bool := baseName fd.name == baseName d.fd.name
  let own (fd : FunDecl) : Bool := fd.name.contains '*' || fd.params.any (fun p => standsForPack p.name || (packOf? p.name).isSome) ||
    !initName fd.name && ds.any (·.fd.name == fd.name)
  let inits (sd : StructDecl) : List FunDecl := sd.earlierInits ++ sd.init.toList
  let fixed (fds : List FunDecl) : Bool := fds.any fun fd => named fd && !own fd
  match d.owner with
  | none => fixed prog.funs
  | some s =>
    if initName d.fd.name then (findStruct prog s).any (fixed <| inits ·) else
      let owners := prog.structs.filter (·.methods.any named)
      owners.all (·.name == s) && owners.any (fixed ·.methods)

/-- The callee of the call `f(args)` whose `*e` gives the arguments `values`: only a declaration
that takes any number of arguments can have them, so where others have the
name of the one that fits, the call names its copy. -/
def unpackCallee (prog : Program) (ds : List PackDecl) (f : Name) (args values : List Expr) : Name :=
  match args with
  | [e] => match unpacked? e, unpackFits prog ds f args 0 with
    | some _, [d] =>
      if d.generics.isEmpty && d.called == f && d.besideFixed prog ds then boundCallee (d.copyCallee prog values.length) else f
    | _, _ => f
  | _ => f

/-- The body of the copy of a function that takes `size` arguments for its
parameter `*name`, where `names` are the variables that stand for it. -/
structure Pack where
  decl : PackDecl
  param : Param
  size : Nat
  ds : List PackDecl
  names : List Name
  /-- The function that gives a reference to an element that may not change. -/
  element : Name

/-- Whether an expression in the statements `body` names the variable `x`. -/
def namedIn (x : Name) (body : List Stmt) : Bool :=
  Stmt.blockMapIn id (fun e => if (exprVars e).contains x then .bool false else e) body != body

/-- The parameters of `ps` before the one that takes any number of arguments, whose
values die unused in `body`, each named by a statement, the last first. A copy
has them after those of `*xs` (`packFirst`), but they die after them. -/
def unusedBefore (ps : List Param) (body : List Stmt) : List Stmt :=
  let before := ps.takeWhile fun p => (packOf? p.name).isNone
  let dies := fun p => p.conv == .owned && !(p.ty.isNum || p.ty == .bool) && !namedIn p.name body
  (before.filter dies).reverse.map fun p => .discard (.place (.var p.name))

/-- The name of `xs`. -/
def Pack.name (b : Pack) : Name := bareName b.param.name

/-- The parameters that stand for `*xs`, as places. -/
def Pack.places (b : Pack) : List Place := (List.range b.size).map fun j => .var (packCopy b.name j)

/-- The element of `xs` at the index `i`. -/
def Pack.elem (b : Pack) (i : Expr) : Expr := .place (.index (.var b.name) i)

/-- The variable that stands for `xs` where it is no more than a value. -/
def Pack.bare (b : Pack) : Name := b.name ++ "*value"

/-- Whether `e` is `xs`, or `xs^` for a `var *xs`. -/
def Pack.source (b : Pack) : Expr → Bool
  | .place (.var y) => b.names.contains y
  | .transfer (.var y) => b.param.conv == .owned && b.names.contains y
  | _ => false

/-- The arguments that `*e` gives for the parameter `*ys` of `d`, when `e` is
`xs` and `ys` has its convention and its type. -/
def Pack.spread (b : Pack) (d : PackDecl) (e : Expr) : Option (List Expr) := do
  let p ← d.pack
  guard (p.conv == b.param.conv && (p.ty == b.param.ty || !d.generics.isEmpty || !b.decl.generics.isEmpty))
  match e with
  | .place (.var y) => if b.names.contains y || y == b.bare then some (b.places.map .place) else none
  | .transfer (.var y) => if b.names.contains y then some (b.places.map .transfer) else none
  | _ => none

/-- The arguments `args` of a call of `f`, one of which may be `*e` (`unpackIn`). -/
def Pack.unpacked (prog : Program) (b : Pack) (f : Name) (args : List Expr) : List Expr :=
  unpackIn prog b.ds (fun _ => .place (.var b.bare)) f args b.spread

/-- The text of `xs`, whose elements `shown` gives: `before`, then the elements
in parentheses, and `after`. -/
def Pack.text (b : Pack) (before : List Expr) (after : String) (shown : Expr → Expr) : Expr :=
  let parts := (List.range b.size).map fun (i : Nat) => [shown (b.elem (.int i))]
  .call "String" (before ++ .str "(" :: [Expr.str ", "].intercalate parts ++ [.str (")" ++ after)])

/-- The argument `e` of a call that writes it, where `xs` is written as a tuple
is. When its elements cannot be written, one of them stands for it. -/
def Pack.shown (b : Pack) (e : Expr) : Expr :=
  if e != .place (.var b.bare) then e
  else if b.decl.writable then b.text [] "" id else b.elem (.int 0)

/-- The place `p` of the body, whose own expressions are rewritten. The index of
an element is an `Int`. -/
def Pack.place (b : Pack) : Place → Place
  | .index (.var y) i => if !b.names.contains y then .index (.var y) i else match i with
    | .int k => .index (.var y) (if k < b.size then .int k else .call packIndex.name [i])
    | .call f args => .index (.var y) (if f == indicesCall then .call packIndex.name args else .call packIndex.name [i])
    | i => .index (.var y) (.call packIndex.name [i])
  | .index p i => .index (b.place p) i
  | .field p f => .field (b.place p) f
  | .transferred p => .transferred (b.place p)
  | p => p

/-- The construction of a list, `made` from the arguments `args`: no initializer of `List` takes any
number of arguments. -/
def listInitWith (made : List Expr → Expr) (args : List Expr) : Expr :=
  if args.any fun e => (unpacked? e).isSome then
    .call (noMatchName "List") (args.map fun e => (unpacked? e).getD (splitKeyword e).2) else made args

/-- The call of `f` with the arguments `args`, which are rewritten already. -/
def Pack.called (prog : Program) (b : Pack) (f : Name) (args : List Expr) : Expr :=
  if args == [.place (.var b.bare)] && (f == "len" || f == "String" || f == "repr") then
    if f == "len" then .call f [.place (.var b.name)]
    else if f == "String" then b.shown (.place (.var b.bare))
    else if !b.decl.writable then .call f [b.elem (.int 0)]
    else b.text [.call packHeadCall [.list (.array b.param.ty 0) []], .str "("] ")" fun e => .call f [e]
  else if f == "String" then .call f ((b.unpacked prog f args).map b.shown)
  else
    let values := b.unpacked prog f args
    .call (unpackCallee prog b.ds f args values) values

/-- The clause `for x in xs` of a comprehension, before what follows, `rest`: one over the indices of `xs`,
where the element at the index stands for `x`. What takes `x^` takes a copy of it. -/
def Pack.clause (b : Pack) (x : Name) (rest : Expr) : Expr :=
  let i := packCopy (x ++ "*at") b.size
  let element := Place.index (.var b.name) (.place (.var i))
  let there (p : Place) : Place := if (splitPlace p).1 == x then MojoGrimoire.Check.rebase element p else p
  let rest := Expr.mapIn id (fun
    | .place p => .place (there p)
    | .copy p => .copy (there p)
    | .transfer p => if p == .var x then .place element else .transfer (there p)
    | .method p m args => .method (there p) m args
    | e => e) rest
  .call forHeader [.place (.var i), .call "range" [.call "len" [.place (.var b.name)]], rest]

/-- The expression `e` of the body, whose own expressions are rewritten. -/
def Pack.expr (prog : Program) (b : Pack) : Expr → Expr
  | .place (.var y) => .place (.var (if b.names.contains y then b.bare else y))
  | .place p => .place (b.place p)
  | .copy (.var y) => .copy (.var (if b.names.contains y then b.bare else y))
  | .copy p => .copy (b.place p)
  | .transfer p => .transfer (b.place p)
  | .call "List" args => listInitWith (.call "List") args
  | .call f [.place (.var x), source, rest] =>
    if (loopBinding? f).isSome && (source == .place (.var b.bare) || b.source source) then b.clause x rest
    else b.called prog f [.place (.var x), source, rest]
  | .call f args => b.called prog f args
  | .method (.var y) m args =>
    let values := b.unpacked prog m args
    let m := unpackCallee prog b.ds m args values
    let args := values
    if !b.names.contains y then .method (.var y) m args
    else if m == "__len__" && args.isEmpty then .call "len" [.place (.var b.name)]
    else if m == "__getitem__" then .place (b.place (.index (.var y) (indices args)))
    else if m.startsWith "__getitem__" then .call packIndex.name [.place (.var b.bare)]
    else .method (.var b.bare) m args
  | .method p m args =>
    let values := b.unpacked prog m args
    .method (b.place p) (unpackCallee prog b.ds m args values) values
  | .listInit t args => listInitWith (.listInit t) args
  | .callValue t c args => .callValue t c (b.unpacked prog "" args)
  | e => e

/-- What stands for a transfer of `xs` that is not a `var *xs`: a call of a
function that the checker rejects. -/
def refusal : Stmt := .discard (.call packPlace.name [.call packValue.name []])

mutual
/-- The statements `body` of a block, inside `depth` loops over `xs`. A loop over
`xs` is one over its indices, whose variable refers to the element, or with
`for var` is a copy of it. `ref ys = xs`, and `var ys = xs^` for a `var *xs`, give
it another name; after the second `xs` has no value. In `_ = xs^` and
`for x in xs^` the transfer of a `var *xs` is a use of `xs`. `xs^.consume_elements(g)` calls `g` for each
element. -/
def Pack.block (prog : Program) (b : Pack) (depth : Nat) : List Stmt → List Stmt
  | [] => []
  | .whileLoop c body :: rest =>
    let plain := Stmt.whileLoop (Expr.mapIn id (b.expr prog) c) (b.block prog depth body)
    let refused := match c with
      | .call _ [.transfer (.var y)] => if b.names.contains y && b.param.conv != .owned then [refusal] else []
      | _ => []
    let loop := match c with
      | .call f [source] => match loopBinding? f, b.source source with
        | some binding, true =>
          let i := packCopy (b.name ++ "*at") depth
          .whileLoop (.call forHeader [.call "range" [.call "len" [.place (.var b.name)]]])
            (.decl i .unknown none :: b.loopBody prog (depth + 1) binding (b.elem (.place (.var i))) body)
        | _, _ => plain
      | _ => plain
    refused ++ loop :: b.block prog depth rest
  | .ifElse c x y :: rest =>
    .ifElse (Expr.mapIn id (b.expr prog) c) (b.block prog depth x) (b.block prog depth y) :: b.block prog depth rest
  | .print args :: rest =>
    let args := Expr.listMapIn id (b.expr prog) args
    -- The elements of a `var *xs` live until the text is written.
    let used := if b.param.conv == .owned && args.contains (.place (.var b.bare)) then
      [.discard (.call "len" [.place (.var b.name)])] else []
    .print (b.unpacked prog "print" (args.map b.shown)) :: used ++ b.block prog depth rest
  | .refDecl y (.place (.var x)) :: rest =>
    .refDecl y (.place (.var x)) ::
      Pack.block prog (if b.names.contains x then { b with names := y :: b.names } else b) depth rest
  | .decl y t (some (.transfer (.var x))) :: rest =>
    if !b.names.contains x then .decl y t (some (.transfer (.var x))) :: b.block prog depth rest
    else if b.param.conv != .owned then
      refusal :: .decl y t (some (.call packValue.name [])) :: b.block prog depth rest
    else
      let gone := x ++ "*gone"
      let late := if namedIn x rest then
        [.decl gone .int none, .print [.place (.var gone)]] else []
      .refDecl y (.place (.var x)) :: late ++ Pack.block prog { b with names := y :: b.names } depth rest
  | s@(.expr (.method (.transferred (.var y)) "consume_elements" [.place (.var g)])) :: rest =>
    -- The function takes each index with its element, from the first on.
    if b.source (.transfer (.var y)) then
      (b.places.zipIdx.map fun (p, i) => .expr (.call g [.int i, .transfer p])) ++ b.block prog depth rest
    else s :: b.block prog depth rest
  | s :: rest =>
    let s := match s with
      | .discard (.transfer (.var y)) => if !b.names.contains y then s else if b.param.conv != .owned then refusal else
        .discard (.call "len" [.place (.var b.name)])
      | .discard e => if b.source e then .discard (.call "len" [.place (.var b.name)]) else Stmt.mapIn id (b.expr prog) s
      | s => match Stmt.mapIn id (b.expr prog) s with
        | .assign p e => .assign (b.place p) e
        | s => s
    s :: b.block prog depth rest

/-- The body of a loop over `xs`, from the declaration of its variable, which
is bound to the element `e`. -/
def Pack.loopBody (prog : Program) (b : Pack) (depth : Nat) (binding : LoopBinding) (e : Expr) :
    List Stmt → List Stmt
  | .decl z t none :: rest =>
    (if z == "_" then [] else if binding == .var then [.decl z t (some e)]
      else [.refDecl z (if binding == .plain && b.param.conv != .read then .call b.element [e, .place (.var b.bare)] else e)]) ++
      b.block prog depth rest
  | body => b.block prog depth body
end

end MojoGrimoire.Parse
