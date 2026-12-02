import MojoGrimoire.Core.Program

/-!
The declarations that the compiler resolves before a function's own
signature, as far as the checker needs them to order the errors of a
signature (#225, #231).

The compiler resolves, in the order of the declarations, each free
function's signature and each struct's fields and initializer, then each
struct's methods; and it resolves a declaration that a body checked before
the function calls or uses where that body refers to it (#231). The
checker does not follow that order yet. Before it reports an error that
the compiler finds as it resolves a signature, it asks which declarations
may come first, from the names that the bodies before it call or use.
That set errs on the large side: a method counts as used when any struct's
method of its name is called, every operator method counts as used, a
struct counts as used when a body reaches a field of a name it declares,
and every type of a called function's or method's signature counts.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The structs that the type `t` names, itself or as its elements. -/
def tyStructs : Ty → List Name
  | .struct s => [s]
  | .list t | .array t _ => tyStructs t
  | _ => []

mutual
/-- The names that the expression `e` calls or constructs, its methods'
names among them, and the structs its literals' types name. -/
def exprNames : Expr → List Name
  | .call f args => f :: exprsNames args
  | .method p m args => m :: placeNames p ++ exprsNames args
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => exprNames a
  | .binary _ a b => exprNames a ++ exprNames b
  | .list t es | .listInit t es => tyStructs t ++ exprsNames es
  | .place p | .transfer p | .copy p => placeNames p
  | .int _ | .bool _ | .str _ => []

/-- The names that the expressions `es` call or construct (`exprNames`). -/
def exprsNames : List Expr → List Name
  | [] => []
  | e :: es => exprNames e ++ exprsNames es

/-- The fields that the place `p` reaches, and the names that its indices
call or construct. -/
def placeNames : Place → List Name
  | .var _ => []
  | .field b x => x :: placeNames b
  | .transferred b => placeNames b
  | .index b i => placeNames b ++ exprNames i
end

/-- The names that the statements `ss` call or construct, and the structs
their declarations' types name. -/
def stmtsNames : List Stmt → List Name
  | [] => []
  | st :: ss => (match st with
      | .decl _ t e => tyStructs t ++ (e.map exprNames).getD []
      | .refDecl _ e | .expr e | .discard e => exprNames e
      | .assign p e => placeNames p ++ exprNames e
      | .print es => exprsNames es
      | .ifElse c a b => exprNames c ++ stmtsNames a ++ stmtsNames b
      | .whileLoop c b => exprNames c ++ stmtsNames b
      | .ret e => (e.map exprNames).getD []
      | .pass | .drop _ => []) ++ stmtsNames ss

/-- The structs that a parameter of type `t` passed `read` leads the
compiler to resolve with the signature: the structs of its elements, when
`t` is a list or an array. -/
def readElemStructs : Ty → List Name
  | .list t | .array t _ => tyStructs t
  | _ => []

/-- Whether the member `m` of the struct `sd` is its method `name`. -/
def isMethod (sd : StructDecl) (name : Name) : Member → Bool
  | .method j => sd.methods[j]?.any (·.name == name)
  | _ => false

/-- The declarations that the compiler resolves before the origin of `f`:
the functions, the structs, with their fields and initializers, and the
methods, with their structs. `f` is a free function, or the method `f.2`
of the struct `s` when `f.1` is `some s`. Before a free function come the
functions and structs declared before it. Before a method come every
function and struct, and the members of the structs declared before its
own and of its own before it, in the order of the declarations. With them
come the functions, the methods and the structs that the bodies of those
functions and members call or use, a struct when they reach a field of
its name, and the structs that the signatures name: the elements of a
`read` list or array parameter, of `f` and of the functions and methods
before it, the result of those before it, and any type of a function or
method called; and, through any number of fields, the structs of the
elements of a field that is a list or an array (#231). -/
def resolvedBefore (prog : Program) (f : Option Name × Name) :
    List FunDecl × List StructDecl × List (Name × FunDecl) := Id.run do
  let order := prog.declOrder
  let funAt (d : Decl) : Option FunDecl := match d with
    | .func i => prog.funs[i]?
    | _ => none
  let structAt (d : Decl) : Option StructDecl := match d with
    | .struct i _ => prog.structs[i]?
    | _ => none
  let isF (d : Decl) : Bool := f.1.isNone && (funAt d).any (·.name == f.2)
  let before : List Decl := match f.1 with
    | none => order.takeWhile (!isF ·)
    | some _ => order
  let funs := before.filterMap funAt
  let structs := before.filterMap structAt
  let own : List FunDecl := match f.1 with
    | none => (prog.funs.find? (·.name == f.2)).toList
    | some s => ((prog.structs.find? (·.name == s)).bind fun sd =>
        sd.methods.find? (·.name == f.2)).toList
  let mut methods : List (Name × FunDecl) := []
  let mut bodies : List (List Stmt) := funs.map (·.body)
  if let some s := f.1 then
    for d in order do
      let .struct i ms := d | continue
      let some sd := prog.structs[i]? | continue
      let mine := sd.name == s
      for m in (if mine then ms.takeWhile (!isMethod sd f.2 ·) else ms) do
        match m with
        | .init => bodies := bodies ++ (sd.init.map (·.body)).toList
        | .deinit => bodies := bodies ++ sd.deinit.toList
        | .method j =>
          if let some fd := sd.methods[j]? then
            methods := methods ++ [(sd.name, fd)]
            bodies := bodies ++ [fd.body]
        | .field _ => pure ()
      if mine then break
  let names := bodies.flatMap stmtsNames
  let called := prog.funs.filter (names.contains ·.name)
  let usedMethods := prog.structs.flatMap fun sd => (sd.methods.filter fun m =>
    names.contains m.name || m.name.startsWith "__").map (sd.name, ·)
  let readElems (fd : FunDecl) : List Name :=
    (fd.params.filter (·.conv == .read)).flatMap (readElemStructs ·.ty)
  let declared := own.flatMap readElems ++
    (funs ++ methods.map (·.2)).flatMap fun fd => tyStructs fd.result ++ readElems fd
  let sigTys := (called ++ usedMethods.map (·.2)).flatMap fun fd =>
    (fd.result :: fd.params.map (·.ty)).flatMap tyStructs
  let reached := prog.structs.filter fun sd => sd.fields.any (names.contains ·.1)
  let mut used := structs.map (·.name) ++ names ++ declared ++ sigTys ++ reached.map (·.name)
  for _ in prog.structs do
    used := used ++ (prog.structs.filter (used.contains ·.name)).flatMap fun sd =>
      sd.fields.flatMap (readElemStructs ·.2)
  let usedStructs := prog.structs.filter (used.contains ·.name)
  pure (funs ++ called, usedStructs, methods ++ usedMethods)

end MojoGrimoire.Check
