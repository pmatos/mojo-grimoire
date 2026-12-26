import MojoGrimoire.Check.Folded
import MojoGrimoire.Elab.Strip
import MojoGrimoire.Elab.TryEarly
import MojoGrimoire.Parse.VariableUses

/-!
Tests whose value a variable makes known (#1907).

A call of a C function counts only where it can run (`MojoGrimoire.Check.checkForeign`),
and a test may be known there although it reads a variable: `c == 4` after `var c = 3`.
Here a body becomes one with a literal in the place of each such read, so that
`MojoGrimoire.Check.instBlock` leaves out what cannot run. The variables are those of the
types `Int` and `Bool`. One that a loop changes has no known value in it. The rule is in
`tests/sweep/c-calls/README.md`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Parse

/-- The variables whose values are known, each with a literal. -/
abbrev KnownValues := List (Name × Expr)

/-- The expression `e` with literals for what operators read of the variables `known`. A call
keeps its arguments, which it may change. -/
def KnownValues.settle (known : KnownValues) : Expr → Expr
  | .place (.var x) => (known.lookup x).getD (.place (.var x))
  | .copy (.var x) => (known.lookup x).getD (.copy (.var x))
  | .unary op a => .unary op (known.settle a)
  | .binary op a b => .binary op (known.settle a) (known.settle b)
  | .temp _ a => known.settle a
  | .withDrops a xs ys zs => .withDrops (known.settle a) xs ys zs
  | e => e

/-- The literal that a variable of the type `t` holds once `e` is stored there, if it is known. -/
def KnownValues.literal? (known : KnownValues) (t : Ty) (e : Expr) : Option Expr :=
  let found := Expr.folding (known.settle e)
  if t == .bool then found.test.map .bool
  else if t == .int then (found.int.filter fun k => -2 ^ 63 ≤ k && k < 2 ^ 63).map .int
  else none

/-- Whether the expression `e` may change the variable `x`: it names it elsewhere than as an operand. -/
def mayStore (x : Name) (e : Expr) : Bool := Parse.Expr.names x (KnownValues.settle [(x, .int 0)] e)

mutual
/-- Whether the statement `s` may change the variable `x`. -/
def changesIn (x : Name) : Stmt → Bool
  | .decl y _ e => x == y || e.any (mayStore x)
  | .ret e => e.any (mayStore x)
  | .refDecl _ e => Parse.Expr.names x e
  | .expr e | .discard e => mayStore x e
  | .assign p e => Parse.Place.names x p || mayStore x e
  | .print es => es.any (mayStore x)
  | .ifElse c a b => mayStore x c || blockChanges x a || blockChanges x b
  | .whileLoop c a => mayStore x c || blockChanges x a
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => false

/-- Whether one of the statements may change the variable `x`. -/
def blockChanges (x : Name) : List Stmt → Bool
  | [] => false
  | s :: b => changesIn x s || blockChanges x b
end

mutual
/-- The block with the tests that `known` and what the block stores make known, and what is
known after it. A handler that no error reaches is empty, and so is the way of a function to
a variable that nothing reads. -/
def settleBlock (prog : Program) (known : KnownValues) : List Stmt → List Stmt × KnownValues
  | [] => ([], known)
  | s :: rest =>
    let (s, known) := settleStmt prog known s
    let (rest, known) := settleBlock prog known rest
    match s with
    | .decl g _ (some (.funRef _)) =>
      let used := rest.filter fun s => !(s matches .drop (.var _) | .dropIfPresent (.var _)) || !Parse.Stmt.blockNames g [s]
      (if Parse.Stmt.blockNames g used then s :: rest else used, known)
    | s => (s :: rest, known)

/-- The statement with its known tests, and what is known after it. -/
def settleStmt (prog : Program) (known : KnownValues) (s : Stmt) : Stmt × KnownValues :=
  let still (b : List Stmt) : KnownValues := known.filter fun (x, _) => !blockChanges x b
  match s with
  | .decl x t e =>
    let others := (still [s]).filter (·.1 != x)
    (s, ((e.bind (known.literal? t)).map ((x, ·))).toList ++ others)
  | .assign (.var x) e =>
    let t : Ty := match known.lookup x with
      | some (.bool _) => .bool
      | some _ => .int
      | none => .unknown
    (s, ((known.literal? t e).map ((x, ·))).toList ++ (still [s]).filter (·.1 != x))
  | .ifElse c a b =>
    if (stripExpr c) matches .call .. then
      -- What runs of the first block before the second one starts is not said here.
      let (a', _) := settleBlock prog known a
      let (b', _) := settleBlock prog (still a) b
      (.ifElse c a' (if c == .call "$try" [] && !blockRaises prog a then [] else b'), still [s])
    else
      let test := known.settle c
      let known := still [.expr c]
      let (a, afterA) := settleBlock prog known a
      let (b, afterB) := settleBlock prog known b
      let left := match (Expr.folding test).test with
        | some true => afterA
        | some false => afterB
        | none => afterA.filter (afterB.contains ·)
      (.ifElse test a b, left)
  | .whileLoop c body =>
    let test := known.settle c
    if (Expr.folding test).test == some false then (.whileLoop test body, known) else
    let known := still [s]
    (.whileLoop (known.settle c) (settleBlock prog known body).1, known)
  | s => (s, still [s])
end

/-- The function `fd` with its known tests. -/
def settledTests (prog : Program) (fd : FunDecl) : FunDecl := { fd with body := (settleBlock prog [] fd.body).1 }

end MojoGrimoire.Check
