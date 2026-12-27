import MojoGrimoire.Check.Abandoned
import MojoGrimoire.Check.PointerCalls
import MojoGrimoire.Core.LoopNames
import MojoGrimoire.Parse.DeadArms
import MojoGrimoire.Parse.IteratorNames
import MojoGrimoire.Parse.IteratorSteps
import MojoGrimoire.Parse.LoopElse
import MojoGrimoire.Parse.Loops
import MojoGrimoire.Parse.VariableUses

/-!
What the body of a loop says about how long the loop needs its iterator (#1825).

A loop over a list that names each element and never uses the name only counts the
elements. Nothing refers to the list then, which dies before the first round if nothing
else uses it. When the body always leaves the loop, an iterator that others make up is asked for
one element alone. What it holds dies once the element is there, after all its moves.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Comptime MojoGrimoire.Elab

/-- Whether a loop with the body `body` runs it once at most: each way through it leaves the
loop. -/
def runsOnce (body : List Stmt) : Bool :=
  leavesBlock body && !blockOwnJump (· == .continueLoop) body

/-- The conditional `e` without the arm that never runs, since its condition is known. -/
def reachedArm : Expr → Option (Id Expr)
  | .call f [c, a, b] =>
    if f != condCall then none else match (plainNorm c).truth? with
    | some true => some (.call f [c, a, .bool false])
    | some false => some (.call f [c, .bool false, b])
    | none => none
  | _ => none

/-- The condition `c` without a right operand that a literal on the left always skips. -/
def reachedCond (c : Expr) : Expr :=
  match c with
  | .binary op a _ => if shortCircuit op a then a else Id.run (Expr.visit reachedArm c)
  | _ => Id.run (Expr.visit reachedArm c)

/-- Whether the types decide if `e` raises: a call of what is no function or struct of the
program, or a subscript. -/
def raisesByType (prog : Program) : Expr → Bool
  | .call f _ => f != condCall && (findCallee prog f).isNone && (calleeStruct prog f).isNone
  | .method p _ _ | .place p | .copy p | .transfer p => !p.isPath
  | .callValue .. => true
  | _ => false

/-- Whether nothing in the `body` of a `try` raises, as its names alone tell. -/
def neverRaises (prog : Program) (body : List Stmt) : Bool :=
  let look (e : Expr) : Option (StateM Bool Expr) := if raisesByType prog e then some (do set true; pure e) else none
  !blockRaises prog body && !((body.mapM (Stmt.visit look)).run false).2

mutual
/-- The statement `s` without the parts that never run: the branches that a literal condition does not
take, and the handler of a `try` in which nothing raises. -/
def reachedStmt (prog : Program) : Stmt → Stmt
  | .ifElse (.call "$try" []) a b =>
    .ifElse (.call "$try" []) (reachedBlock prog a) (if neverRaises prog a then [] else reachedBlock prog b)
  | .ifElse c a b =>
    .ifElse (reachedCond c) (if canTake c true then reachedBlock prog a else []) (if canTake c false then reachedBlock prog b else [])
  | .whileLoop c body => .whileLoop (reachedCond c) (if canTake c true then reachedBlock prog body else [])
  | s => Id.run (Stmt.visit reachedArm s)

/-- The block `ss` without the parts that never run: those of its statements, and what stands after one
that always leaves the block. -/
def reachedBlock (prog : Program) : List Stmt → List Stmt
  | [] => []
  | s :: ss => reachedStmt prog s :: if leavesBlock [s] then [] else reachedBlock prog ss
end

mutual
/-- Whether the statement `s` has an assignment to `x` or to a part of it. -/
def assignsTo (x : Name) : Stmt → Bool
  | .assign p _ => (splitPlace p).1 == x
  | .ifElse _ a b => blockAssignsTo x a || blockAssignsTo x b
  | .whileLoop _ body => blockAssignsTo x body
  | _ => false

/-- `assignsTo` for some statement of the block `ss`. -/
def blockAssignsTo (x : Name) : List Stmt → Bool
  | [] => false
  | s :: ss => assignsTo x s || blockAssignsTo x ss
end

/-- Whether the `body` of the loop `loop` needs the element `x`: a part of it that may run names `x`, or
any part assigns to an `x` that may not change, which is an error there too. -/
def ForLoop.needs (loop : ForLoop) (prog : Program) (x : Name) (body : List Stmt) : Bool :=
  Stmt.blockNames x (reachedBlock prog body) || loop.inner.fixed.contains x && blockAssignsTo x body

/-- The declaration of the element `x` for a `body` that names it only in parts that never
run. It has no value. -/
def ForLoop.unread (loop : ForLoop) (x : Name) (body : List Stmt) : List Stmt :=
  if Stmt.blockNames x body then ((loop.inner.lookup x).map (.decl x · none)).toList else []

/-- The loop `loop`, which gives a reference to each element, when its `body` does not need the
element `x`: one that only counts them, over a list, a view, or an iterator over one. An array
stays, and so do an element that the program calls `_` and a list of views, whose type says what
they show. -/
def ForLoop.counting (loop : ForLoop) (prog : Program) (x : Name) (body : List Stmt) : ForLoop :=
  if x == "_" || loop.needs prog x body || (loop.inner.lookup x).any isView then loop else
  match loop.next, loop.setup.reverse with
  | [.refDecl y _], .decl cursor _ (some (.method _ "$positions" [])) :: .refDecl _ source :: _ =>
    if y != x || source matches .method _ "$iterate" _ | .method _ "$reverse" _ then loop else
    { loop with next := .discard (.call rangeNext [.place (.var cursor)]) :: loop.unread x body }
  | [.refDecl y _], .decl it t _ :: _ =>
    if y != x || !walksElements t then loop else
    let left := "$left" ++ toString loop.outer.vars.length
    { loop with
      setup := loop.setup ++ [.decl left .int (some (.method (.var it) "$least" []))]
      more := .binary .gt (.place (.var left)) (.int 0)
      next := .assign (.var left) (.binary .sub (.place (.var left)) (.int 1)) :: loop.unread x body
      inner := loop.inner.push left .int, outer := loop.outer.push left .int }
  | _, _ => loop

/-- The uses that keep each thing that the iterator of `setup` holds: a list, or a reference to one,
and no number or function, nor what it has given to another. Those of what `repeat` makes on its way to what it keeps are over. -/
def heldUses (setup : List Stmt) : List Stmt :=
  let given (x : Name) : Bool := setup.any fun
    | .decl _ _ (some (.method (.transferred (.var y)) _ _)) | .decl _ _ (some (.transfer (.var y))) => x == y
    | _ => false
  setup.filter (fun | .decl x .. => !given x | _ => true) |>.filterMap fun
    | .refDecl x _ => if x.startsWith "$items" then some (.discard (.method (.var x) "$positions" [])) else none
    | .decl x t _ =>
      if t.isNum || t matches .fn .. | .bool || (rangeType? t).isSome ||
        repeatedNames.any (fun y => y != "$repeated" && x.startsWith y) then none else some (.discard (.place (.var x)))
    | _ => none

/-- The loop `loop` over the iterator `source`, when its `body` runs once at most. What a function
makes up of others keeps all that it holds until it has its element: otherwise the next round
needs it, and the last one takes nothing. `product` lets go of what it copied first, and then of the
iterators from the last to the first. An
element that `__next__` returns goes to its name at once, unless nothing uses it. -/
def ForLoop.asking (loop : ForLoop) (source : Expr) (body : List Stmt) : ForLoop :=
  if !runsOnce body then loop else
  match loop.next with
  | [.decl h _ (some e), .decl y u _] =>
    if h.startsWith nextName && !y.startsWith (unusedName "") then { loop with next := [.decl y u (some e)] } else made
  | [.decl h _ none, .ifElse c [.assign _ e] stop, .decl y u _] =>
    if h.startsWith nextName && !y.startsWith (unusedName "") then { loop with next := [.decl y u none, .ifElse c [.assign (.var y) e] stop] } else made
  | _ => made
where
  /-- What the loop over the iterator that a function makes up does. -/
  made : ForLoop :=
    match source with
    | .call f _ => match iteratorCallee? f with
      | some g =>
        let (copied, uses) := (heldUses loop.setup).partition fun
          | .discard (.place (.var x)) => x.startsWith "$held"
          | _ => false
        { loop with next := loop.next ++ copied ++ if g == "product" || !copied.isEmpty then uses.reverse else uses }
      | none => loop
    | _ => loop

end MojoGrimoire.Parse
