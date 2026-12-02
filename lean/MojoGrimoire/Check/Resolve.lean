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
method of its name is called, every operator method counts as used, and a
struct counts as used when a used function's or method's signature, or a
used struct's field, names it.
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

/-- The names that the indices of the place `p` call or construct. -/
def placeNames : Place → List Name
  | .var _ => []
  | .field b _ | .transferred b => placeNames b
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

/-- The declarations that the compiler resolves before the origin of `f`:
the functions, the structs, with their fields and initializers, and the
methods, with their structs. `f` is a free function, or the method `f.2`
of the struct `s` when `f.1` is `some s`. Before a free function come the
functions and structs declared before it; before a method, every function
and struct, and the methods before it. With them come the functions, the
methods and the structs that their bodies call or use, and the structs
that those name in their signatures and fields (#231). -/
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
  let mut methods : List (Name × FunDecl) := []
  if let some s := f.1 then
    for sd in prog.structs do
      if sd.name == s then
        methods := methods ++ (sd.methods.takeWhile (·.name != f.2)).map (sd.name, ·)
        break
      methods := methods ++ sd.methods.map (sd.name, ·)
  let names := funs.flatMap (stmtsNames ·.body) ++ methods.flatMap (stmtsNames ·.2.body)
  let called := prog.funs.filter (names.contains ·.name)
  let usedMethods := prog.structs.flatMap fun sd => (sd.methods.filter fun m =>
    names.contains m.name || m.name.startsWith "__").map (sd.name, ·)
  let sigTys := (called ++ usedMethods.map (·.2)).flatMap fun fd =>
    (fd.result :: fd.params.map (·.ty)).flatMap tyStructs
  let mut used := structs.map (·.name) ++ names ++ sigTys
  for _ in prog.structs do
    used := used ++ (prog.structs.filter (used.contains ·.name)).flatMap fun sd =>
      sd.fields.flatMap (tyStructs ·.2)
  let usedStructs := prog.structs.filter (used.contains ·.name)
  pure (funs ++ called, usedStructs, methods ++ usedMethods)

end MojoGrimoire.Check
