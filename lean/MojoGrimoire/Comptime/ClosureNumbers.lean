import MojoGrimoire.Core.Closure

/-!
The numbers of the functions inside others, a `def` in a block and a `lambda` (#2504).

A declaration that is generic is checked once, and a run has a copy of it for each use. What the
checks tell of a function inside it holds for the one in each copy. Two of these may have one name
and one body, so only its place in the text tells which one it is: its number.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- The next number, as the mark at the end of a written head. -/
def nextHeadNumber : StateM Nat Expr := modifyGet fun n => (headNumber (n + 1), n + 1)

mutual
/-- The place `p` with a number for each `lambda` in it. -/
def Place.numberClosures : Place → StateM Nat Place
  | .var x => pure (.var x)
  | .field p f => return .field (← Place.numberClosures p) f
  | .index p i => return .index (← Place.numberClosures p) (← Expr.numberClosures i)
  | .transferred p => return .transferred (← Place.numberClosures p)
  | .deref x e => return .deref x (← Expr.numberClosures e)

/-- The expression `e` with a number for each `lambda` in it. -/
def Expr.numberClosures : Expr → StateM Nat Expr
  | .place p => return .place (← Place.numberClosures p)
  | .transfer p => return .transfer (← Place.numberClosures p)
  | .copy p => return .copy (← Place.numberClosures p)
  | .call f args => do
    let args ← Expr.listNumberClosures args
    if f == lambdaCall then return .call f (args ++ [← nextHeadNumber]) else return .call f args
  | .method p m args => return .method (← Place.numberClosures p) m (← Expr.listNumberClosures args)
  | .unary op a => return .unary op (← Expr.numberClosures a)
  | .binary op a b => return .binary op (← Expr.numberClosures a) (← Expr.numberClosures b)
  | .list t es => return .list t (← Expr.listNumberClosures es)
  | .listInit t es => return .listInit t (← Expr.listNumberClosures es)
  | .callValue t c args => return .callValue t (← Expr.numberClosures c) (← Expr.listNumberClosures args)
  | .withDrops e pre early post => return .withDrops (← Expr.numberClosures e) pre early post
  | .temp x e => return .temp x (← Expr.numberClosures e)
  | e => pure e

/-- The expressions `es`, each with a number for each `lambda` in it. -/
def Expr.listNumberClosures : List Expr → StateM Nat (List Expr)
  | [] => pure []
  | e :: es => return (← Expr.numberClosures e) :: (← Expr.listNumberClosures es)
end

mutual
/-- The statement with a number for each function inside it. -/
def Stmt.numberClosures : Stmt → StateM Nat Stmt
  | .decl x t init => return .decl x t (← init.mapM Expr.numberClosures)
  | .refDecl x e => return .refDecl x (← Expr.numberClosures e)
  | .assign p e => return .assign (← Place.numberClosures p) (← Expr.numberClosures e)
  | .expr e => return .expr (← Expr.numberClosures e)
  | .discard e => return .discard (← Expr.numberClosures e)
  | .print es => return .print (← Expr.listNumberClosures es)
  | .ifElse c a b => do
    let c ← match c with
      | .call "$def" head => pure (.call nestedCall (head ++ [← nextHeadNumber]))
      | c => Expr.numberClosures c
    return .ifElse c (← Stmt.listNumberClosures a) (← Stmt.listNumberClosures b)
  | .whileLoop c body => return .whileLoop (← Expr.numberClosures c) (← Stmt.listNumberClosures body)
  | .ret e => return .ret (← e.mapM Expr.numberClosures)
  | s => pure s

/-- The statements with a number for each function inside them. -/
def Stmt.listNumberClosures : List Stmt → StateM Nat (List Stmt)
  | [] => pure []
  | s :: ss => return (← Stmt.numberClosures s) :: (← Stmt.listNumberClosures ss)
end

/-- The program with a number for each function inside another. -/
def withClosureNumbers (p : Program) : Program :=
  let fn (fd : FunDecl) : StateM Nat FunDecl := do pure { fd with body := ← Stmt.listNumberClosures fd.body }
  let read : StateM Nat Program := do
    let funs ← p.funs.mapM fn
    let structs ← p.structs.mapM fun sd => do pure { sd with
      init := ← sd.init.mapM fn, methods := ← sd.methods.mapM fn
      replacedInits := ← sd.replacedInits.mapM fn, deinit := ← sd.deinit.mapM Stmt.listNumberClosures }
    let constants ← p.constants.mapM fun c => do pure { c with value := ← c.value.mapM Expr.numberClosures }
    let defaults ← p.defaults.mapM fun (g, ds) => do pure (g, ← ds.mapM fun (x, e) => do pure (x, ← Expr.numberClosures e))
    let signatures ← p.signatures.mapM fun (g, sig) => do
      pure (g, { sig with params := ← sig.params.mapM fun q => do pure { q with default := ← q.default.mapM Expr.numberClosures } })
    pure { p with funs, structs, constants, defaults, signatures }
  (read.run 0).1

end MojoGrimoire.Comptime
