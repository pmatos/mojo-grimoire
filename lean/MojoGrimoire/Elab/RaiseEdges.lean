import MojoGrimoire.Core.Way
import MojoGrimoire.Check.Block
import MojoGrimoire.Elab.TryEarly
import MojoGrimoire.Elab.ReadOrder

/-!
The ways out of a call that raises (#1592).

A statement that may raise has a second way out: to the handler, to the
cleanup, or out of the function. A value that this way still needs lives
until the statement is done, even where the ordinary way assigns the
variable again without reading it. Elaboration sees such a way as a branch
that raises, put after each statement that may raise and, where the
statement assigns or returns, before it too (`edgeBlock`). Once the ends of
the values are placed, the branches go, and what died at the start of their
other side dies right after the statement (`clearEdges`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The branch that raises, after a statement or before it. -/
def edge (after : Bool) : Stmt :=
  .ifElse (.temp (if after then "$afterRaise" else "$beforeRaise") (.bool false))
    [.expr (.call "$raise" [])] []

/-- The branches that stand for the ways out of `s` when it raises, before
it and after it. A value that `s` assigns to, or that lives no longer than a
`return`, needs the first. A `raise` has its own way out, and a statement
with blocks holds those of its condition in them (`edgeStmt`). -/
def edgesOf (prog : Program) (s : Stmt) : List Stmt × List Stmt :=
  match s with
  | .assign .. => if stmtRaises prog s then ([edge false], [edge true]) else ([], [])
  | .ret _ => if stmtRaises prog s then ([edge false], []) else ([], [])
  | .expr (.call "$raise" _) | .ifElse .. => ([], [])
  | .whileLoop c _ => if conditionRaises prog || exprRaises prog c then ([], [edge true]) else ([], [])
  | s => if stmtRaises prog s then ([], [edge true]) else ([], [])

mutual
/-- The statement `s` with the ways out of its condition at the start of its
blocks, and those of the statements in them. What runs as the body of a `with`
is left without an error can raise too, before its first statement: a value that
the handler outside the `with` reads lives until there, though no error may
reach that handler (#1918). -/
def edgeStmt (prog : Program) (s : Stmt) : Stmt :=
  match s with
  | .ifElse c a b =>
    let own := if !guardedHead c && c != .call "$finally" [] && (conditionRaises prog || exprRaises prog c)
      then [edge true] else []
    let left := if c == .call "$leaving" [] then [edge true] else own
    .ifElse c (own ++ edgeBlock prog a) (left ++ edgeBlock prog b)
  | .whileLoop c body =>
    .whileLoop c ((if conditionRaises prog || exprRaises prog c then [edge true] else []) ++ edgeBlock prog body)
  | s => s

/-- The block `b` with the ways out of each statement that may raise. -/
def edgeBlock (prog : Program) (b : List Stmt) : List Stmt :=
  match b with
  | [] => []
  | s :: rest => (edgesOf prog s).1 ++ edgeStmt prog s :: ((edgesOf prog s).2 ++ edgeBlock prog rest)
end

mutual
/-- The explicit statement `s` without the branches that `edgeBlock` put in.
What dies as such a branch is not taken dies there, if it is still present.
Before an assignment it is the value that the store replaces, and before a
`return` it is a variable that dies as the function ends. -/
def clearEdge (s : Stmt) : List Stmt :=
  match s with
  | .ifElse c a b => match edgeOf c with
    | some true => (b.filterMap dropOf).map .dropIfPresent
    | some false => []
    | none => [.ifElse c (clearEdges a) (clearEdges b)]
  | .whileLoop c body => [.whileLoop c (clearEdges body)]
  | s => [s]

/-- The explicit block `b` without the branches that `edgeBlock` put in. -/
def clearEdges (b : List Stmt) : List Stmt :=
  match b with
  | [] => []
  | s :: rest => clearEdge s ++ clearEdges rest
end

mutual
/-- Whether a branch of `s` has a head that stands for a way out already. No
program that is parsed holds one. -/
def edgedStmt (s : Stmt) : Bool :=
  match s with
  | .ifElse c a b => (edgeOf c).isSome || edgedBlock a || edgedBlock b
  | .whileLoop _ body => edgedBlock body
  | _ => false

/-- Whether a branch of the block `b` has such a head. -/
def edgedBlock (b : List Stmt) : Bool :=
  match b with
  | [] => false
  | s :: rest => edgedStmt s || edgedBlock rest
end

/-- The slots `sl` that the pointers in the value that `s` stores may point to. -/
def storedPointed (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) : List Place :=
  let t := match s with
    | .decl _ t _ => some t
    | .assign p _ => placeTyOf prog env p
    | _ => none
  (t.filter holdsPointer).elim [] fun t => if namesAny t then sl.inScope env else sl.pointed t

/-- The drops `ds` that follow the statement `s`, with those of the value that
`s` stored, or of what holds it, last: the others die as its call returns,
before the store. Only what the pointers in that value may point to, `pointed`, outlives it. -/
def storedLast (pointed : List Place) (s : Stmt) (ds : List Stmt) : List Stmt :=
  match filled s with
  | none => ds
  | some q =>
    let own (d : Stmt) : Bool := (dropOf d).any (placeOverlaps q)
    let under (d : Stmt) : Bool := (dropOf d).any fun p => pointed.any (placeOverlaps p)
    let before := ds.filter (!own ·)
    let own := ds.filter own
    -- A value that lives on needs what it points to, which then is not among `ds`.
    if own.isEmpty then before else before.filter (!under ·) ++ own ++ before.filter under

mutual
/-- `settleBlock` in the blocks of `s`. -/
def settleStmt (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) : Stmt :=
  match s with
  | .ifElse c a b => .ifElse c (settleBlock prog sl env a) (settleBlock prog sl env b)
  | .whileLoop c body => .whileLoop c (settleBlock prog sl env body)
  | s => s

/-- The explicit block `b`, with the slots `sl` and the variables `env` in scope, where a value that is
stored by a statement that may raise, and not used, dies after those that only the way out of that
statement still needed (`storedLast`). -/
def settleBlock (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) : List Stmt :=
  match b with
  | [] => []
  | s :: rest =>
    let (sl', env') := scopeAfter prog sl env s
    let rest' := settleBlock prog sl' env' rest
    settleStmt prog sl env s :: if (filled s).isSome && stmtRaises prog s then
      storedLast (storedPointed prog sl env s) s (rest'.takeWhile isDrop) ++ rest'.dropWhile isDrop else rest'
end

end MojoGrimoire.Elab
