import MojoGrimoireGen.Basic
import MojoGrimoireGen.Checksum

/-!
The generator of programs of the scalar fragment (#294, #500): a `main`
whose statements declare, assign and print `Int` and `Bool` variables,
with `if`, `else` and `while`, as the predicate `scalarBlock` of
`MojoGrimoire.Soundness` describes them. It writes programs as the parser
reads them, before inference, so that the printer writes each back as its
source (`MojoGrimoire.Print`).

The generator keeps a context of the variables in scope, with their types
and whether each holds a value on every path, and picks only productions
that are valid there, as Csmith does for C:

- an expression reads only variables that hold a value, and has the type
  its place expects;
- `var x: T` with no value is followed at once by statements that give
  `x` a value on every path: an assignment, or an `if` and `else` that
  both assign it, so that the program targets the analysis of
  initialization;
- every `while` is bounded by a counter of its own, which its body reads
  but never writes and whose last statement increments: `while c < k:`,
  with `k` at most 4 and loops nested at most two deep, so that every
  program terminates;
- each name is fresh, so that no declaration hides another.

The program's behaviour must not depend on what the compiler may choose,
so the generator avoids, by construction:

- `//` and `%` by a value that may be `0` or `-1`: their right operand is
  a literal from 2 to 9 or from -9 to -2;
- an operation on literals alone whose exact value, which Mojo computes on
  `IntLiteral`s before it is an `Int`, does not fit in 62 bits: its left
  operand stands in for it;
- unary `-` on a literal, which the parser reads as a negative literal.
-/

namespace MojoGrimoireGen.Scalar

open MojoGrimoire.Core MojoGrimoireGen

/-- A variable in scope: its name, its type (`Int` or `Bool`), whether it
holds a value on every path, and whether it is a loop's counter, which no
generated statement but its increment writes. -/
structure Var where
  name : Name
  ty : Ty
  init : Bool
  counter : Bool := false
  deriving Repr

/-- The variables in scope, the latest first. -/
abbrev Ctx := List Var

/-- The variables of `ctx` of the type `t` that hold a value. -/
def readable (ctx : Ctx) (t : Ty) : List Name :=
  (ctx.filter fun v => v.ty == t && v.init).map (·.name)

/-- The variables of `ctx` that a generated assignment may write: all but
the counters. -/
def writable (ctx : Ctx) : List Var := ctx.filter (!·.counter)

/-- `ctx` with the variable `x` holding a value. -/
def setInit (ctx : Ctx) (x : Name) : Ctx :=
  ctx.map fun v => if v.name == x then { v with init := true } else v

/-- The variables of `outer` with whether each holds a value after a block
whose context ends as `inner`: the block's own variables go out of scope. -/
def restrict (outer inner : Ctx) : Ctx :=
  outer.map fun v => { v with init := (inner.find? (·.name == v.name)).any (·.init) }

/-- The variables of `outer` after an `if` whose two blocks end as `yes`
and `no`: one holds a value when it held one before, or when both blocks
give it one. -/
def join (outer yes no : Ctx) : Ctx :=
  let y := restrict outer yes
  let n := restrict outer no
  (outer.zip (y.zip n)).map fun (v, a, b) => { v with init := v.init || (a.init && b.init) }

/-- An `Int` literal: mostly small, sometimes near the limits of 32 and 64
bits, so that arithmetic wraps. -/
def intLit : G Int :=
  weighted [(6, do let k ← below 21; pure ((k : Int) - 5)),
    (2, do let k ← below 1000; pure (k : Int)),
    (1, pick [2147483647, -2147483648, 4294967296, 4611686018427387903, -4611686018427387903] 0)]
    (pure 0)

/-- A divisor that is never `0` or `-1`: from 2 to 9, or from -9 to -2. -/
def divisor : G Int := do
  let k : Int := ((← between 2 9) : Int)
  if ← chance 1 3 then pure (-k) else pure k

/-- The exact value of an `Int` expression of literals alone, as Mojo
computes it on `IntLiteral`s; `none` for an expression that reads a
variable. -/
def literalValue : Expr → Option Int
  | .int k => some k
  | .unary .neg a => (literalValue a).map (- ·)
  | .binary op a b => do
    let f ← op.arith
    pure (f (← literalValue a) (← literalValue b))
  | _ => none

/-- Whether `e` is an operation on literals alone whose exact value does
not fit in 62 bits. -/
def literalTooWide (e : Expr) : Bool :=
  (literalValue e).any fun v => v.natAbs ≥ 2 ^ 62

/-- The arithmetic operation `op` on `a` and `b`, or `a` when the two are
literals alone whose exact result is too wide. -/
def arith (op : BinOp) (a b : Expr) : Expr :=
  let e := .binary op a b
  if literalTooWide e then a else e

/-- The negation of `a`, which a literal folds into. -/
def neg : Expr → Expr
  | .int k => .int (-k)
  | a => if literalTooWide (.unary .neg a) then a else .unary .neg a

/-- A literal or an `Int` variable of `ctx` that holds a value. -/
def intLeaf (ctx : Ctx) : G Expr := do
  let vs := readable ctx .int
  if !vs.isEmpty && (← chance 3 5) then pure (.place (.var (← pick vs "")))
  else pure (.int (← intLit))

/-- An `Int` expression over the variables of `ctx`, at most `d` operators
deep. -/
def genInt (ctx : Ctx) : Nat → G Expr
  | 0 => intLeaf ctx
  | d + 1 => weighted [
      (3, intLeaf ctx),
      (4, do
        let op ← pick [.add, .sub, .mul] .add
        pure (arith op (← genInt ctx d) (← genInt ctx d))),
      (1, do
        let op ← pick [.floorDiv, .mod] .floorDiv
        pure (arith op (← genInt ctx d) (.int (← divisor)))),
      (1, do pure (neg (← genInt ctx d)))]
    (intLeaf ctx)

/-- A `Bool` expression over the variables of `ctx`, at most `d`
operators deep. -/
def genBool (ctx : Ctx) : Nat → G Expr
  | 0 => boolLeaf
  | d + 1 => weighted [
      (2, boolLeaf),
      (4, do
        let op ← pick [.lt, .le, .gt, .ge, .eq, .ne] .lt
        pure (.binary op (← genInt ctx d) (← genInt ctx d))),
      (2, do
        let op ← pick [.and, .or] .and
        pure (.binary op (← genBool ctx d) (← genBool ctx d))),
      (1, do
        let op ← pick [.eq, .ne] .eq
        pure (.binary op (← genBool ctx d) (← genBool ctx d))),
      (1, do pure (.unary .not (← genBool ctx d)))]
    boolLeaf
where
  /-- A literal or a `Bool` variable of `ctx` that holds a value. -/
  boolLeaf : G Expr := do
    let vs := readable ctx .bool
    if !vs.isEmpty && (← chance 3 5) then pure (.place (.var (← pick vs "")))
    else pure (.bool (← chance 1 2))

/-- An expression of the type `t`, `Int` or `Bool`. -/
def genOf (ctx : Ctx) (t : Ty) (d : Nat) : G Expr :=
  if t == .bool then genBool ctx d else genInt ctx d

/-- The shape of a program: the most operators an expression nests, the
most statements a block holds, and the most blocks a statement nests. -/
structure Shape where
  exprDepth : Nat := 2
  blockLength : Nat := 4
  nesting : Nat := 2
  /-- Whether the checksum's values are printed as they are folded in. -/
  verbose : Bool := false
  deriving Repr

/-- `x = e` for `e` of the type of `x`. -/
def assignTo (sh : Shape) (ctx : Ctx) (x : Name) (t : Ty) : G Stmt := do
  pure (.assign (.var x) (← genOf ctx t sh.exprDepth))

/-- A statement that holds no block: a declaration, an assignment, a
`print`, or `pass`. -/
def simple (sh : Shape) (ctx : Ctx) : G (List Stmt × Ctx) := do
  let targets := writable ctx
  weighted [
    (4, do
      let t ← pick [.int, .bool] .int
      let x ← fresh "v"
      let e ← genOf ctx t sh.exprDepth
      -- Inference gives an unannotated declaration the type of its value.
      let annot ← if ← chance 2 3 then pure t else pure .unknown
      pure ([.decl x annot (some e)], { name := x, ty := t, init := true } :: ctx)),
    (1, do
      let t ← pick [.int, .bool] .int
      let x ← fresh "u"
      let a ← assignTo sh ctx x t
      pure ([.decl x t none, a], { name := x, ty := t, init := true } :: ctx)),
    (if targets.isEmpty then 0 else 3, do
      let v ← pick targets ⟨"", .int, false, false⟩
      pure ([← assignTo sh ctx v.name v.ty], setInit ctx v.name)),
    (3, do
      let n ← between 1 3
      let args ← (List.range n).mapM fun _ => do
        genOf ctx (← pick [.int, .int, .bool] .int) sh.exprDepth
      pure ([.print args], ctx)),
    (1, pure ([.pass], ctx))]
    (pure ([.pass], ctx))

mutual
/-- A statement in the context `ctx`, with `n` more levels of blocks
allowed and inside `loops` loops, and the context after it. Some
productions write two statements, so it gives a list. -/
def genStmt (sh : Shape) (ctx : Ctx) (loops : Nat) : Nat → G (List Stmt × Ctx)
  | 0 => simple sh ctx
  | n + 1 => do
    weighted [
      (6, simple sh ctx),
      (2, do
        let c ← genBool ctx sh.exprDepth
        let (yes, cy) ← genBlock sh ctx loops n
        if ← chance 1 2 then
          let (no, cn) ← genBlock sh ctx loops n
          pure ([.ifElse c yes no], join ctx cy cn)
        else pure ([.ifElse c yes []], join ctx cy ctx)),
      (if loops < 2 then 2 else 0, do
        let k ← fresh "c"
        let bound ← between 1 4
        let ctx' := { name := k, ty := .int, init := true, counter := true } :: ctx
        let extra ← chance 1 4
        let cond0 : Expr := .binary .lt (.place (.var k)) (.int bound)
        let cond ← if extra then do pure (.binary .and cond0 (← genBool ctx' 1)) else pure cond0
        let (body, _) ← genBlock sh ctx' (loops + 1) n
        let step : Stmt := .assign (.var k) (.binary .add (.place (.var k)) (.int 1))
        -- What the body gives a value need not hold one after the loop,
        -- which may run no iteration.
        pure ([.decl k .int (some (.int 0)), .whileLoop cond (body ++ [step])], ctx')),
      (1, do
        -- `var x: T` with no value, then an `if` and `else` that both
        -- give it one.
        let t ← pick [.int, .bool] .int
        let x ← fresh "u"
        let ctx' := { name := x, ty := t, init := false } :: ctx
        let c ← genBool ctx sh.exprDepth
        let (yes, cy) ← genBlock sh ctx' loops n
        let (no, cn) ← genBlock sh ctx' loops n
        let a ← assignTo sh cy x t
        let b ← assignTo sh cn x t
        pure ([.decl x t none, .ifElse c (yes ++ [a]) (no ++ [b])], setInit ctx' x))]
      (simple sh ctx)
termination_by n => (n, 0, 0)

/-- A block of one to `sh.blockLength` statements in the context `ctx`,
and the context at its end, with its own variables still in it. -/
def genBlock (sh : Shape) (ctx : Ctx) (loops : Nat) (n : Nat) : G (List Stmt × Ctx) := do
  let len ← between 1 sh.blockLength
  genStmts sh ctx loops n len
termination_by (n, 2, 0)

/-- `len` statements in the context `ctx`, and the context after them. -/
def genStmts (sh : Shape) (ctx : Ctx) (loops : Nat) (n : Nat) : Nat → G (List Stmt × Ctx)
  | 0 => pure ([], ctx)
  | len + 1 => do
    let (s, ctx₁) ← genStmt sh ctx loops n
    let (rest, ctx₂) ← genStmts sh ctx₁ loops n len
    pure (s ++ rest, ctx₂)
termination_by len => (n, 1, len)
end

/-- A program of the scalar fragment of the shape `sh`: a `main` that
starts by declaring the checksum's accumulator and ends by folding every
variable that holds a value into it and printing it, so that every value
it computes is seen (`MojoGrimoireGen.Checksum`). -/
def genProgram (sh : Shape := {}) : G Program := do
  let (body, ctx) ← genBlock sh [] 0 sh.nesting
  let folds := (ctx.filter (·.init)).reverse.flatMap fun v =>
    fold sh.verbose (.place (.var v.name)) v.ty
  -- The fragment has no strings, and `main` is its one function: the
  -- checkpoint prints the checksum alone.
  pure (mainProgram (accDecl :: body ++ folds ++ [.print [.place acc]]))

end MojoGrimoireGen.Scalar
