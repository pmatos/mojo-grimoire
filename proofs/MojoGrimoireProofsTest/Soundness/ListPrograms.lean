import MojoGrimoireGen.Scalar

/-!
A generator of programs with lists of numbers and truth values in the
variables of their functions, for the test that the elaboration ends every
value once (`EndedPrograms`): elements read and written, `len`, `append`,
`pop`, literals, and calls that change a variable in place. Some programs
stop with an index out of bounds, and the checker rejects some.
-/

namespace MojoGrimoireTest.Soundness.ListPrograms

open MojoGrimoire.Core MojoGrimoireGen
open MojoGrimoireGen.Scalar (Ctx Var readable writable)

/-- The variable `x` as an expression. -/
def var (x : Name) : Expr := .place (.var x)

/-- The functions that a program may define beside `main`. -/
def signatures : List (Name × List Param × Ty) := [
  ("f", [⟨.read, "a", .int⟩, ⟨.owned, "b", .int⟩, ⟨.mutable, "c", .int⟩], .int),
  ("g", [⟨.read, "a", .int⟩], .int),
  ("h", [⟨.mutable, "p", .bool⟩, ⟨.owned, "q", .bool⟩, ⟨.read, "a", .int⟩], .bool)]

/-- An index of the list `x`, often one of its elements, or the number that `other` makes. -/
def index (x : Name) (other : G Expr) : G Expr := weighted [
    (5, do pure (.int ((← below 3 : Nat) - 1))),
    (2, pure (.binary .sub (.call "len" [var x]) (.int 1))),
    (3, other)]
  other

/-- The arguments of a call, whose values `value` makes: a `mut` parameter gets a
variable of its own, and no other argument reads it. -/
def arguments (value : Ctx → Ty → G Expr) (ctx : Ctx) : List Param → G (Option (List Expr))
  | [] => pure (some [])
  | p :: ps => do
    if p.conv == .mutable then
      match ((writable ctx).filter (·.ty == p.ty)).map (·.name) with
      | [] => pure none
      | xs => do
        let x ← pick xs ""
        pure ((← arguments value (ctx.filter (·.name != x)) ps).map (var x :: ·))
    else do
      let e ← value ctx p.ty
      pure ((← arguments value ctx ps).map (e :: ·))

/-- An expression of the type `t`, a number or a truth value, at most `d` operators
deep, that may call the functions `fs`. -/
def value (fs : List Name) (ctx : Ctx) (t : Ty) : Nat → G Expr
  | 0 => Scalar.genOf ctx t 0
  | d + 1 => do
    let lists := readable ctx (.list t)
    let all := readable ctx (.list .int) ++ readable ctx (.list .bool)
    let callees := signatures.filter fun (f, _, r) => fs.contains f && r == t
    let leaf := Scalar.genOf ctx t 0
    let operator : G Expr := if t == .int then do
        pure (Scalar.arith (← pick [.add, .sub, .mul] .add) (← value fs ctx .int d) (← value fs ctx .int d))
      else weighted [
          (2, do pure (.binary (← pick [.lt, .gt, .eq, .le] .lt) (← value fs ctx .int d) (← value fs ctx .int d))),
          (3, do pure (.binary (← pick [.and, .or] .and) (← value fs ctx .bool d) (← value fs ctx .bool d))),
          (1, do pure (.unary .not (← value fs ctx .bool d)))]
        leaf
    weighted [
        (3, leaf), (5, operator),
        (if lists.isEmpty then 0 else 5, do
          let x ← pick lists ""
          pure (.place (.index (.var x) (← index x (value fs ctx .int d))))),
        (if all.isEmpty || t != .int then 0 else 2, do pure (.call "len" [var (← pick all "")])),
        (if callees.isEmpty then 0 else 2, do
          let (f, ps, _) ← pick callees ("", [], .int)
          match ← arguments (fun ctx t => value fs ctx t d) ctx ps with
          | some args => pure (.call f args)
          | none => leaf)]
      leaf

/-- A literal of one to three elements of the type `t`. -/
def literal (fs : List Name) (ctx : Ctx) (t : Ty) : G Expr := do
  pure (.list .unknown (← (List.range (← between 1 3)).mapM fun _ => value fs ctx t 1))

/-- A number or a truth value. -/
def someType : G Ty := pick [.int, .bool] .int

/-- A statement that changes the list `x` of the type `t`. -/
def change (fs : List Name) (ctx : Ctx) (x : Name) (t : Ty) : G (List Stmt × Ctx) := do
  let popped : G Expr := do
    let i ← index x (value fs ctx .int 1)
    pure (.method (.var x) "pop" (← pick [[], [.int 0], [i]] []))
  weighted [
      (3, do pure ([.expr (.method (.var x) "append" [← value fs ctx t 2])], ctx)),
      (1, do pure ([.expr (← popped)], ctx)),
      (2, do
        let y ← fresh "v"
        pure ([.decl y .unknown (some (← popped))], ⟨y, t, true, false⟩ :: ctx)),
      (4, do pure ([.assign (.index (.var x) (← index x (value fs ctx .int 1))) (← value fs ctx t 2)], ctx)),
      (2, do pure ([.assign (.var x) (← literal fs ctx t)], ctx))]
    (pure ([.pass], ctx))

/-- A statement with no block in it, and the variables after it. -/
def simple (fs : List Name) (ctx : Ctx) : G (List Stmt × Ctx) := do
  let lists := (writable ctx).filterMap fun v => match v.ty with | .list t => some (v.name, t) | _ => none
  let plain := (writable ctx).filter fun v => v.ty == .int || v.ty == .bool
  weighted [
      (3, do
        let t ← someType
        let x ← fresh "l"
        pure ([.decl x (.list t) (some (← literal fs ctx t))], ⟨x, .list t, true, false⟩ :: ctx)),
      (if lists.isEmpty then 0 else 8, do
        let (x, t) ← pick lists ("", .int)
        change fs ctx x t),
      (3, do
        let t ← someType
        let x ← fresh "v"
        pure ([.decl x .unknown (some (← value fs ctx t 2))], ⟨x, t, true, false⟩ :: ctx)),
      (if plain.isEmpty then 0 else 4, do
        let v ← pick plain ⟨"", .int, true, false⟩
        pure ([.assign (.var v.name) (← value fs ctx v.ty 2)], ctx)),
      (3, do pure ([.print (← (List.range (← between 1 3)).mapM fun _ => do value fs ctx (← someType) 2)], ctx)),
      (1, do pure ([.expr (← value fs ctx (← someType) 2)], ctx))]
    (pure ([.pass], ctx))

mutual

/-- A statement with at most `n` levels of blocks, and the variables after it. -/
def statement (fs : List Name) (result : Option Ty) (ctx : Ctx) : Nat → G (List Stmt × Ctx)
  | 0 => simple fs ctx
  | n + 1 => weighted [
      (8, simple fs ctx),
      (2, do
        let c ← value fs ctx .bool 2
        let yes ← block fs result ctx n (← between 1 3)
        let no ← if ← chance 1 2 then block fs result ctx n (← between 1 3) else pure []
        pure ([.ifElse c yes no], ctx)),
      (1, do
        let k ← fresh "c"
        let body ← block fs result (⟨k, .int, true, true⟩ :: ctx) n (← between 1 3)
        pure ([.decl k .int (some (.int 0)), .whileLoop (.binary .lt (var k) (.int (← between 1 3)))
          (.assign (.var k) (.binary .add (var k) (.int 1)) :: body)], ctx)),
      (1, do
        let c ← value fs ctx .bool 1
        let e ← result.mapM fun t => value fs ctx t 1
        pure ([.ifElse c [.ret e] []], ctx))]
    (simple fs ctx)
termination_by n => (n, 0, 0)

/-- A block of `len` statements. -/
def block (fs : List Name) (result : Option Ty) (ctx : Ctx) (n : Nat) : Nat → G (List Stmt)
  | 0 => pure []
  | len + 1 => do
    let (s, ctx) ← statement fs result ctx n
    pure (s ++ (← block fs result ctx n len))
termination_by len => (n, 1, len)

end

/-- A program of `main` and some of the functions of `signatures`. -/
def genProgram : G Program := do
  let picked ← signatures.filterM fun _ => chance 1 3
  let fs := picked.map (·.1)
  let funs ← picked.mapM fun (f, ps, r) => do
    let ctx : Ctx := ps.map fun p => ⟨p.name, p.ty, true, p.conv == .read⟩
    -- A function calls none: no run is without an end.
    let body ← block [] (some r) ctx 2 (← between 1 4)
    pure (⟨f, ps, r, body ++ [.ret (some (← value [] ctx r 1))], none, false⟩ : FunDecl)
  let body ← block fs none [] 2 (← between 3 8)
  let funs := funs ++ (mainProgram body).funs
  pure { mainProgram body with funs, order := (List.range funs.length).map .func }

end MojoGrimoireTest.Soundness.ListPrograms
