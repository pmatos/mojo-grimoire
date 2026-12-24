import MojoGrimoire.Check.FreeFunctions

/-!
The declarations that the compiler may resolve before a function's own
signature, as far as the checker needs them to order the errors of a
signature (#225, #231).

The compiler resolves, in the order of first occurrence by name, each free
function's signature and each struct's fields and initializer, then each
struct's methods; and it resolves a declaration that a body checked before
the function calls or uses where that body refers to it (#231). The
checker does not follow that order yet. Before it reports an error that
the compiler finds as it resolves a signature, it asks which declarations
may come first. It answers broadly, by name: everything declared before
the function, and everything whose name appears in the text of what it
has already, until nothing more joins. The human chose this broad rule
on 2026-12-02 over a precise walk of what the compiler resolves: it may
take in more than the compiler resolves, which only keeps the error that
the checker reported before, never a wrong one.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

mutual
/-- The structs that the type `t` names, itself, as its elements or in a
function type. -/
def tyStructs : Ty → List Name
  | .struct s => [heldStruct s]
  | .listIter (.struct "$text") _ => []
  | .list t | .listIter t _ | .array t _ => tyStructs t
  | .fn ps r _ => paramsStructs ps ++ tyStructs r
  | .num _ | .bool | .str _ | .string | .noneType | .unknown => []

/-- The structs that the types of the parameters `ps` of a function type
name. -/
def paramsStructs : FnParams → List Name
  | .nil => []
  | .cons _ _ t ps => tyStructs t ++ paramsStructs ps
end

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
  | .funRef f => [f]
  | .callValue _ c args => exprNames c ++ exprsNames args
  | .int _ | .num _ | .bool _ | .str _ => []

/-- The names that the expressions `es` call or construct (`exprNames`). -/
def exprsNames : List Expr → List Name
  | [] => []
  | e :: es => exprNames e ++ exprsNames es

/-- The fields that the place `p` reaches, and the names that its indices
call or construct. -/
def placeNames : Place → List Name
  | .var x => [x]
  | .field b x => x :: placeNames b
  | .transferred b => placeNames b
  | .index b i => placeNames b ++ exprNames i
  | .deref _ e => exprNames e
end

/-- The names that the statements `ss` call or construct, and the structs
their declarations' types name. -/
def stmtsNames : List Stmt → List Name
  | [] => []
  | st :: ss => (match st with
      | .decl x t e => x :: tyStructs t ++ (e.map exprNames).getD []
      | .refDecl x e => x :: exprNames e
      | .expr e | .discard e => exprNames e
      | .assign p e => placeNames p ++ exprNames e
      | .print es => exprsNames es
      | .ifElse c a b => exprNames c ++ stmtsNames a ++ stmtsNames b
      | .whileLoop c b => exprNames c ++ stmtsNames b
      | .ret e => (e.map exprNames).getD []
      | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => []) ++ stmtsNames ss

/-- Whether the member `m` of the struct `sd` is its method `name`. -/
def isMethod (sd : StructDecl) (name : Name) : Member → Bool
  | .method j => sd.methods[j]?.any (·.name == name)
  | _ => false

/-- The declarations that the compiler may resolve before the origin of
`f`: functions, structs, and methods with their structs. `f` is a free
function, or the method `f.2` of the struct `s` when `f.1` is `some s`.
The set starts with the functions and structs before a free function
in type order (`typeOrder`, #854), or, before a method, with every
function and struct and the members of the structs declared before
its own and of its own before it,
in the order of the declarations. It grows by name until nothing more
joins: a function, a struct or a method joins when its name appears in
the text of what has joined, and a struct also when one of its fields'
names does. For a method, the earlier members are already in the set,
so a struct contributes no further method bodies. Every operator method
joins, and `f` itself never does. Its signature resolves the types it
reaches separately, and its body comes after its origin (#225). An
initializer before the last one of its struct joins neither. -/
def resolvedBefore (prog : Program) (f : Option Name × Name) :
    List FunDecl × List StructDecl × List (Name × FunDecl) := Id.run do
  let order := typeOrder prog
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
  let funText (fd : FunDecl) : List Name :=
    fd.params.flatMap (fun prm => prm.name :: tyStructs prm.ty) ++ tyStructs fd.result ++
      stmtsNames fd.body ++ fd.originNames
  let mut funs := before.filterMap funAt
  let mut structs := (before.filterMap structAt).map (·.name)
  let mut methods : List (Name × FunDecl) := []
  let mut bodies : List (List Stmt) := []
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
            if !replacedInitName fd.name then methods := methods ++ [(sd.name, fd)]
        | .field _ => pure ()
      if mine then break
  let structText (sd : StructDecl) : List Name :=
    sd.fields.flatMap (fun (x, t) => x :: tyStructs t) ++ (sd.init.map funText).getD [] ++
      (sd.deinit.map stmtsNames).getD [] ++
      (if f.1.isSome then [] else (sd.methods.filter (!replacedInitName ·.name)).flatMap fun m => m.name :: funText m)
  let bound := prog.structs.foldl (fun n sd => n + 1 + sd.methods.length) prog.funs.length
  for _ in [0:bound] do
    let names := bodies.flatMap stmtsNames ++ funs.flatMap funText ++
      methods.flatMap (funText ·.2) ++ structs ++
      (prog.structs.filter (structs.contains ·.name)).flatMap structText
    let moreFuns := prog.funs.filter fun fd =>
      names.contains fd.name && !funs.contains fd && !(f.1.isNone && fd.name == f.2)
    let moreStructs := (prog.structs.filter fun sd => !structs.contains sd.name &&
      (names.contains sd.name || sd.fields.any (names.contains ·.1))).map (·.name)
    let moreMethods := prog.structs.flatMap fun sd => (sd.methods.filter fun m =>
      (names.contains m.name || m.name.startsWith "__") && !replacedInitName m.name &&
        f != (some sd.name, m.name) && !methods.contains (sd.name, m)).map (sd.name, ·)
    if moreFuns.isEmpty && moreStructs.isEmpty && moreMethods.isEmpty then break
    funs := funs ++ moreFuns
    structs := structs ++ moreStructs
    methods := methods ++ moreMethods
  pure (funs, prog.structs.filter (structs.contains ·.name), methods)

end MojoGrimoire.Check
