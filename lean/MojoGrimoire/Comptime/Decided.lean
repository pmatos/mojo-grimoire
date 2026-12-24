import MojoGrimoire.Core.Comptime
import MojoGrimoire.Core.Program
import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Comptime.Matching
import MojoGrimoire.Comptime.Redeclared

/-!
Which conditions are known before anything is computed.

A condition in a declaration with parameters is known only when it holds, or
does not, for all values of them, and one copy of the declaration treats it
as every other copy does: a variable that only the branch not taken uses
dies on the way to the other, as in an `if` of the running program
(`tests/sweep/comptime-if/README.md`). So each condition has a number, by
which what the declaration tells of it is kept for its copies.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The callee that gives a condition its number: `$at(n, c)`. -/
def numberCall : Name := "$at"

/-- The condition `c` with the next number, unless it marks a statement of
another kind. -/
def numberCondition (c : Expr) : StateM Nat Expr := do
  let marks := match c with
    | .call f _ => f.startsWith "$" && f != ctIfCall && f != condCall
    | _ => false
  if marks then return c
  let n ← get
  set (n + 1)
  pure (.call numberCall [.int n, c])

mutual
/-- The statement with a number for each condition in it. -/
def numberStmt : Stmt → StateM Nat Stmt
  | .ifElse c a b => do pure (.ifElse (← numberCondition c) (← numberBlock a) (← numberBlock b))
  | .whileLoop c body => do pure (.whileLoop (← numberCondition c) (← numberBlock body))
  | s => pure s

/-- The statements with a number for each condition in them. -/
def numberBlock : List Stmt → StateM Nat (List Stmt)
  | [] => pure []
  | s :: ss => do pure ((← numberStmt s) :: (← numberBlock ss))
end

/-- The program with a number for each condition of an `if` or a `while`, once
the patterns of its compile-time code are conditions (`withoutPatterns`), and
a constant that shares its name is an error (`onceDeclared`). -/
def numbered (p : Program) : Program :=
  let read (args : List Param) (b : List Stmt) := numberBlock (onceDeclared (args.map (·.name, false)) (withoutPatterns p.cases b))
  let fn (fd : FunDecl) : StateM Nat FunDecl := do pure { fd with body := ← read fd.params fd.body }
  let read : StateM Nat Program := do
    let funs ← p.funs.mapM fn
    let structs ← p.structs.mapM fun sd => do pure { sd with
      init := ← sd.init.mapM fn, methods := ← sd.methods.mapM fn
      replacedInits := ← sd.replacedInits.mapM fn, deinit := ← sd.deinit.mapM (read []) }
    pure { p with funs, structs }
  (read.run 0).1

/-- The number of a condition, if it has one, and the condition. -/
def numberOf : Expr → Option Nat × Expr
  | .call f [.int n, c] => if f == numberCall then (some n.toNat, c) else (none, .call f [.int n, c])
  | c => (none, c)

/-- Records what is known of the condition with the number `n`. -/
def decide_ (n : Option Nat) (known : Option Bool) : M Unit := do
  if let some n := n then modify fun st => { st with decided := (n, known) :: st.decided }

/-- What is known of the condition with the number `n` in every copy of its
declaration, or `here` when nothing tells. -/
def decided? (n : Option Nat) (here : Option Bool) : M (Option Bool) := do
  let st ← get
  pure ((n.bind fun k => st.decided.lookup k).getD here)

mutual
/-- Whether the statement leaves the loop around it with `break`. -/
def Stmt.breaks : Stmt → Bool
  | .loopExit k => k == .breakLoop
  | .ifElse _ a b => Stmt.blockBreaks a || Stmt.blockBreaks b
  | _ => false

/-- Whether one of the statements leaves the loop around them with `break`. -/
def Stmt.blockBreaks : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.breaks s || Stmt.blockBreaks ss
end

/-- Whether no path goes on after the last of the statements. -/
def ends : Nat → List Stmt → Bool
  | 0, _ => false
  | n + 1, ss => match ss.getLast? with
    | some (.ret _) | some (.loopExit _) => true
    | some (.expr (.call f _)) => f == "$raise"
    | some (.ifElse (.call f _) a b) =>
      if f == "$finally" then ends n a || ends n b else ends n a && ends n b
    | some (.ifElse (.bool true) a _) => ends n a
    | some (.ifElse _ a b) => ends n a && ends n b
    | some (.whileLoop (.bool true) b) => !Stmt.blockBreaks b
    | _ => false

mutual
/-- Whether the statement reads the value that the variable `x` has before
it, and whether it gives `x` a new value on every path. -/
def Stmt.readsFirst (x : Name) : Stmt → Bool × Bool
  | .assign (.var y) e => (Expr.names x e, y == x)
  | .decl y _ e => (e.any (Expr.names x), y == x)
  | .ifElse c a b =>
    let (r, k) := Stmt.blockReadsFirst x a
    let (r', k') := Stmt.blockReadsFirst x b
    (Expr.names x c || r || r', k && k')
  | .whileLoop c body => (Expr.names x c || (Stmt.blockReadsFirst x body).1, false)
  | s => (Stmt.names x s, false)

/-- Whether the statements read the value that the variable `x` has before
them, and whether they give it a new one (`Stmt.readsFirst`). -/
def Stmt.blockReadsFirst (x : Name) : List Stmt → Bool × Bool
  | [] => (false, false)
  | s :: ss =>
    let (r, k) := Stmt.readsFirst x s
    if r then (true, k) else if k || ends 100 [s] then (false, true) else Stmt.blockReadsFirst x ss
end

end MojoGrimoire.Comptime
