import MojoGrimoireGen.Full.Stmt

/-!
Raising in the generator over the whole subset (#1793): the statement
`raise Error("…")` under an `if`, and the state of the variables where an
error may arrive.

An operation raises only where its error has somewhere to go: in the body
of a `try` with an `except`, or in a function declared `raises`. A handler
may run after any step of its `try` body. So in the handler a variable
holds a value only if it did before the `try` and the body never moves it,
and a list has the length it had only if the body never replaces it, even
when the body gives the variable another value later. A `finally` may run
after any step of the body, the `else` and the handler. Nothing in a
`finally` raises, moves a variable from outside it, or gives one, or a part
of one that is a struct or a tuple, another value whole: the model accepts
such an assignment, but not the program once elaborated
(`f_finally_assign.mojo.held` in `tests/sweep/raising/`).

More shapes on which the model is behind the compiler are left out
(`tests/sweep/raising/`):

- a block of a `try` assigns a struct or tuple from outside it whole, or
  such a part of one
  (`try_declared_outside`, `try_set_outside`, `try_assign_after_raise`,
  `a_S_handler_assigns`, `try_else_assign`, `try_part_assign`);
- a variable whose end shows is used by the handler, but not after the
  statement (`try_kept_for_handler`, `try_else_after_inner`);
- a function that may raise assigns a struct or tuple that it takes as
  `mut` whole, or such a part of one (`g_mut_assign.mojo.held`);
- the result of a call that may raise is never read (`a_unread_result`);
- a `raise` stands in a loop that its `try` encloses (`try_raise_in_loop`);
- a body that holds a loop ends with a `raise` under no `if`
  (`try_handler_value_loop`);
- a destructor calls a function (`raise_destructor_calls`).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- `raise Error("m")`. -/
def raiseError (m : String) : Stmt := .expr (.call "$raise" [.call "Error" [.str m]])

/-- The start of a handler: nothing, or `except e:` and `print("caught", e)`. -/
def caughtStmts : Option Name → List Stmt
  | some e => [.decl e .unknown (some (.call "$caught" [])), .print [.str "caught", .place (.var e)]]
  | none => []

/-- A `try` of the statements `body`, with the handler `handler?`, and the
blocks of `else` and `finally`, each empty when there is none, as the
parser reads it. -/
def tryCatch (body : List Stmt) (handler? : Option (List Stmt)) (other last : List Stmt) : Stmt :=
  let body := if other.isEmpty then body else [.ifElse (.call "$success" []) body other]
  let inner := match handler? with
    | some handler => [Stmt.ifElse (.call "$try" []) body handler]
    | none => body
  match inner, last with
  | [s], [] => s
  | ss, last => .ifElse (.call "$finally" []) ss last

/-- Whether a loop stands among the statements `ss`. -/
def hasLoop (ss : List Stmt) : Bool := ss.any (· matches .whileLoop ..)

/-- Whether a `raise` may stand here: an error has somewhere to go, and no
loop is on its way. -/
def mayRaise (c : Ctx) : Bool := c.raiseDepth == some c.depth

/-- The variables `pre` after some step of blocks that began with them and
end as each of `ends`. -/
def interrupted (pre : List Var) (ends : List (List Var)) : List Var :=
  ends.foldl (init := pre) fun vs inner => vs.map fun v => match inner.find? (·.name == v.name) with
    | some w =>
      let v' := (restrict [v] inner).headD v
      { v' with init := v.init && !w.moved, minLen := if w.reset then 0 else v.minLen }
    | none => v

/-- The variables where two paths meet that both started with them. -/
def merge (a b : List Var) : List Var := join a a b

/-- The variables `after` a `try` without its `finally`, once the `finally`
ran, whose block, which gives none of them another value and moves none,
ends as `inner`. -/
def afterFinally (after inner : List Var) : List Var :=
  after.map fun v => match inner.find? (·.name == v.name) with
    | some w => { v with stored := v.stored || w.stored, minLen := max v.minLen w.minLen }
    | none => v

/-- `if c:` with at most two statements and a `raise`. What the branch
moves still holds its value after the `if`, but nothing uses it there when
a `finally` runs on the way of the error: the model rejects the program
(`f_moved_then_raise` in `tests/sweep/raising/`). A test that reads no variable
gives way to one of the checksum, since a `raise` that always runs makes
what follows it dead, and nothing checks dead code. -/
def raiseStmt (env : Env) (sh : Shape) : GC (List Stmt) := do
  let c ← testOf env sh (always := true)
  let pre := (← get).vars
  let ss ← (List.range (← lift (below 3))).mapM fun _ => simpleStmt env sh
  let post := (← get).vars
  modify fun c => { c with vars := (restrict pre post).zip pre |>.map fun (v, p) =>
    let init := p.init && !(c.guarded && v.moved && !p.moved)
    { v with init, minLen := p.minLen, pinned := p.pinned, frozen := p.frozen } }
  newStatement
  pure [.ifElse c (ss.flatten ++ [raiseError (← lift (fresh "m"))]) []]

end MojoGrimoireGen.Full
