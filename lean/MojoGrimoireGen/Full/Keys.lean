import MojoGrimoireGen.Full.Env
import MojoGrimoire.Check.Folded

/-!
The keys of the calls that a program selects a member of (#1866).

The parser gives each call or literal that a method, a field or a subscript
follows, `String(n).upper()`, a key of its own (`Place.deref`): the number
of those before it in the text of its function. A generator makes the parts
of a statement in another order than the text has them, so it leaves each
key empty, and `keyed` gives a finished function all of them at once.

The same walk settles the tests of a string, `if s:` and `not s`. The
checker rejects one in a program where a constant test makes code dead
(`programFolds`, #346), which only the whole program tells, and the check
of the elaborated program does so too where a `finally` stands anywhere,
since elaboration may leave a constant test there
(`r_test_after_finally.mojo.held` in `tests/sweep/finally/`). A generator
writes such a test with `emptyTest`, and there the walk turns it into a
comparison with the empty text.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoireGen

/-- The place that a member of the value of `e` is selected from, whose key
`keyed` gives. -/
def valuePlace (e : Expr) : Place := .deref "" e

/-- The test of the string `e`, which `keyed` settles. -/
def emptyTest (e : Expr) : Expr := .unary .truth e

/-- The monad of the walk: whether a constant test makes code dead in the
program, and the number of the next key. -/
abbrev Keyed := ReaderT Bool (StateM Nat)

mutual
/-- The place `p` with its keys, from the number in the state on. -/
def keyPlace : Place → Keyed Place
  | .var x => pure (.var x)
  | .deref _ e => do
    let e ← keyExpr e
    let k ← get
    set (k + 1)
    pure (.deref s!"$ref{k}" e)
  | .field p f => do pure (.field (← keyPlace p) f)
  | .index p i => do
    let p ← keyPlace p
    pure (.index p (← keyExpr i))
  | .transferred p => do pure (.transferred (← keyPlace p))

/-- The expression `e` with its keys. -/
def keyExpr : Expr → Keyed Expr
  -- The value of an `Optional` is a place only where one is stored to or a
  -- part of it is meant.
  | .place (.deref _ (.method p m es)) => do
    let p ← keyPlace p
    pure (.method p m (← keyExprs es))
  | .place p => do pure (.place (← keyPlace p))
  | .transfer p => do pure (.transfer (← keyPlace p))
  | .copy p => do pure (.copy (← keyPlace p))
  -- `a if c else b` stands with its test first.
  | .call "$if" [c, a, b] => do
    let a ← keyExpr a
    let c ← keyExpr c
    pure (.call "$if" [c, a, ← keyExpr b])
  | .call "+=" [.place p, e] => do
    let p ← keyPlace p
    pure (.call "+=" [.place p, ← keyExpr e])
  | .call "-=" [.place p, e] => do
    let p ← keyPlace p
    pure (.call "-=" [.place p, ← keyExpr e])
  | .call "*=" [.place p, e] => do
    let p ← keyPlace p
    pure (.call "*=" [.place p, ← keyExpr e])
  | .call f es => do pure (.call f (← keyExprs es))
  | .method p m es => do
    let p ← keyPlace p
    pure (.method p m (← keyExprs es))
  | .unary .not (.unary .truth a) => do
    let a ← keyExpr a
    pure (if ← read then .binary .eq a (.str "") else .unary .not a)
  | .unary .truth a => do
    let a ← keyExpr a
    pure (if ← read then .binary .ne a (.str "") else a)
  | .unary op a => do pure (.unary op (← keyExpr a))
  | .binary op a b => do
    let a ← keyExpr a
    pure (.binary op a (← keyExpr b))
  | .list t es => do pure (.list t (← keyExprs es))
  | .listInit t es => do pure (.listInit t (← keyExprs es))
  | .callValue t c es => do
    let c ← keyExpr c
    pure (.callValue t c (← keyExprs es))
  | e => pure e

/-- The expressions `es` with their keys, in their order. -/
def keyExprs : List Expr → Keyed (List Expr)
  | [] => pure []
  | e :: es => do
    let e ← keyExpr e
    pure (e :: (← keyExprs es))
end

mutual
/-- The statement `s` with its keys. -/
def keyStmt : Stmt → Keyed Stmt
  | .decl x t (some e) => do pure (.decl x t (some (← keyExpr e)))
  | .refDecl x e => do pure (.refDecl x (← keyExpr e))
  | .assign p e => do
    let p ← keyPlace p
    pure (.assign p (← keyExpr e))
  | .expr e => do pure (.expr (← keyExpr e))
  | .discard e => do pure (.discard (← keyExpr e))
  | .print es => do pure (.print (← keyExprs es))
  -- The handler of a `try` stands before its `else`.
  | .ifElse (.call "$try" []) [.ifElse (.call "$success" []) body other] handler => do
    let body ← keyBlock body
    let handler ← keyBlock handler
    pure (.ifElse (.call "$try" []) [.ifElse (.call "$success" []) body (← keyBlock other)] handler)
  | .ifElse c a b => do
    let c ← keyExpr c
    let a ← keyBlock a
    pure (.ifElse c a (← keyBlock b))
  | .whileLoop c b => do
    let c ← keyExpr c
    pure (.whileLoop c (← keyBlock b))
  | .ret (some e) => do pure (.ret (some (← keyExpr e)))
  | s => pure s

/-- The statements `ss` with their keys, in their order. -/
def keyBlock : List Stmt → Keyed (List Stmt)
  | [] => pure []
  | s :: ss => do
    let s ← keyStmt s
    pure (s :: (← keyBlock ss))
end

/-- The function `fd` with the keys that the parser gives it, in a program
where a constant test makes code dead when `folds` holds. -/
def keyed (folds : Bool) (fd : FunDecl) : FunDecl :=
  { fd with body := (keyBlock fd.body folds).run' 0 }

/-- The struct or trait `sd`, as `keyed`. -/
def keyedStruct (folds : Bool) (sd : StructDecl) : StructDecl :=
  { sd with init := sd.init.map (keyed folds), methods := sd.methods.map (keyed folds),
            deinit := sd.deinit.map fun b => (keyBlock b folds).run' 0 }

mutual
/-- Whether the statement `s` is a `finally` or holds one. -/
def finallyIn : Stmt → Bool
  | .ifElse c a b => c == .call "$finally" [] || finallyInBlock a || finallyInBlock b
  | .whileLoop _ b => finallyInBlock b
  | _ => false

/-- Whether one of the statements `ss` is a `finally` or holds one. -/
def finallyInBlock : List Stmt → Bool
  | [] => false
  | s :: ss => finallyIn s || finallyInBlock ss
end

/-- The program `prog` with the keys that the parser gives it, and its tests
of strings settled. -/
def keyedProgram (prog : Program) : Program :=
  let folds := programFolds prog || prog.funs.any (finallyInBlock ·.body)
  { prog with structs := prog.structs.map (keyedStruct folds), funs := prog.funs.map (keyed folds) }

end MojoGrimoireGen.Full
