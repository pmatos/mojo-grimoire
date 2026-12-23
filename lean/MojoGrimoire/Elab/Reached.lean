import MojoGrimoire.Elab.TryEarly
import MojoGrimoire.Check.Reach

/-!
The branches of an `if` that can run (#1593).

A branch that a literal condition rules out never runs, and a handler that
no error of its protected body reaches never runs either. Neither keeps a
value alive before its `if`: the slots live there are those of the branch
that can run (`armsRun`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether an error may leave the statement `s`: as `stmtRaises`, but a
`try` catches what its protected body raises, an `else` clause sends on
only what it raises itself, and a branch that a literal condition rules
out never runs. -/
def stmtLeaks (prog : Program) : Stmt → Bool
  | .ifElse c a b =>
    if c == .call "$try" [] then
      (a matches [.ifElse (.call "$success" []) ..] | [.ifElse (.call "$leaving" []) ..] && blockLeaks prog a) ||
        blockLeaks prog b
    else if c == .call "$success" [] || c == .call "$leaving" [] then blockLeaks prog b
    else if c == .call "$finally" [] then blockLeaks prog a || blockLeaks prog b
    else dunderRaises prog || exprRaises prog c || (canTake c true && blockLeaks prog a) ||
      (canTake c false && blockLeaks prog b)
  | .whileLoop c b => dunderRaises prog || exprRaises prog c || blockLeaks prog b
  | s => stmtRaises prog s

/-- Whether an error may leave the block `b`. -/
def blockLeaks (prog : Program) : List Stmt → Bool
  | [] => false
  | s :: b => stmtLeaks prog s || blockLeaks prog b
end

mutual
/-- Whether the statement `s` may leave by the way `w`: an error as
`stmtLeaks` says, a `return` anywhere in it, a `break` or a `continue`
that no loop in it takes, and the failure of a case that no `match` in it
takes. -/
def stmtTakes (prog : Program) (w : Way) (s : Stmt) : Bool :=
  match s with
  | .ret _ => w == .returned || (w == .raised && stmtLeaks prog s)
  | .loopExit k => w == .exit k
  | .ifElse c a b => if w == .raised then stmtLeaks prog (.ifElse c a b)
      else if c == casesHead && w == .exit .nextCase then blockTakes prog w b
      else blockTakes prog w a || blockTakes prog w b
  | .whileLoop c b => match w with
    | .raised => stmtLeaks prog (.whileLoop c b)
    | .returned => blockTakes prog w b
    | .exit .nextCase => blockTakes prog w b
    | .exit _ => false
  | s => w == .raised && stmtLeaks prog s

/-- Whether the block `b` may leave by the way `w`. -/
def blockTakes (prog : Program) (w : Way) : List Stmt → Bool
  | [] => false
  | s :: b => stmtTakes prog w s || blockTakes prog w b
end

/-- The ways other than its normal end by which the first block `a` of an
`if` headed by `c` may leave to its second, when it is the protected body of
a `finally`, or that of a `$leaving`, whose errors go past it. -/
def waysOf (prog : Program) (c : Expr) (a : List Stmt) : List Way :=
  if c == .call "$finally" [] then Way.all.filter (blockTakes prog · a)
  else if c == .call "$leaving" [] then Way.all.filter fun w => w != .raised && blockTakes prog w a
  else []

/-- Whether an error of the protected body of a `try` whose first block
is `a` may reach its handler: the body is the first block of an `else`
clause, or of a `$leaving`, when there is one. -/
def handlerReached (prog : Program) : List Stmt → Bool
  | [.ifElse (.call "$success" []) body _] | [.ifElse (.call "$leaving" []) body _] => blockLeaks prog body
  | a => blockLeaks prog a

/-- Whether each branch of an `if` headed by `c` whose first block is `a`
can run: a literal condition rules one out, the handler of a `try`
runs only when an error of its body reaches it, and the cases after a case
only when it may fail. -/
def armsRun (prog : Program) (c : Expr) (a : List Stmt) : Bool × Bool :=
  (canTake c true, if c == .call "$try" [] then handlerReached prog a
    else if c == casesHead then blockTakes prog (.exit .nextCase) a else canTake c false)

/-- The slots live at the start of the branches of an `if`, `yes` and
`no`, or their summaries, as the `if` reads them: those of a branch that
cannot run are those of the other (`armsRun`). -/
def runArms {α : Type} (run : Bool × Bool) (yes no : α) : α × α :=
  (if run.1 then yes else no, if run.2 then no else yes)

end MojoGrimoire.Elab
