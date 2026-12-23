import MojoGrimoire.Parse.Parser
import MojoGrimoire.Parse.Unpacking

/-!
The names that `var`, `ref` and `for` bind: one, or those of a pattern that
takes a tuple apart (#1332).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the place `p` has an element in it, whose index a program
computes. -/
def hasElement : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => hasElement p
  | .index .. => true
  | .deref .. => true

/-- The place that the pattern `e` of a `for` or a `var` stores into, one
without elements: those of an element are read once more than the loop
runs, which the model does not follow (#1819). -/
def targetPlace (e : Expr) : P Place := do
  match e with
  | .place p => if hasElement p then fail "outside the subset: a pattern with an element in it" else pure p
  | _ => fail "expected a name"

/-- Reads what `var`, `ref` or `for` binds, up to the symbol that `stop`
tells, before which a comma may stand: a name, or a pattern `a, (b, c), _` as the tuple literal of its
parts. The compiler has no pattern `*b`: its part is a name that no element
of a tuple is bound to. `value` reads a place that exists already, as `s.a`. -/
def namePattern (value : P Expr) (stop : Tok → Bool) : Nat → P Expr
  | 0 => fail "a pattern too long"
  | n + 1 => do
    let first ← part n
    if ← atSym "," then return .call tupleCall (first :: (← rest n)) else return first
where
  /-- Reads one part of a pattern. -/
  part (n : Nat) : P Expr := do
    if ← acceptKw "var" then
      match ← bare n with
      | .call "$var" [p] => pure (.call varPart [p])
      | p => pure (.call varPart [p])
    else if ← acceptKw "ref" then pure (.call refPart [← bare n])
    else bare n
  /-- Reads one part after a `var` of its own. -/
  bare (n : Nat) : P Expr := do
    if ← acceptSym "(" then
      let p ← namePattern value (· == .sym ")") n
      expectSym ")"
      pure p
    else if ← acceptSym "*" then pure (.place (.var ("*" ++ (← declName))))
    else if (← peek2) == some (.sym ".") || (← peek2) == some (.sym "[") then
      return .place (← targetPlace (← value))
    else pure (.place (.var (← declName)))
  /-- Reads the parts after the first, where a comma may follow the last. -/
  rest : Nat → P (List Expr)
    | 0 => fail "a pattern too long"
    | n + 1 => do
      unless ← acceptSym "," do return []
      if (← peek).any stop then return []
      let p ← part n
      pure (p :: (← rest n))

/-- Reads how a `for` binds its names, before them. -/
def loopKeyword : P LoopBinding := do
  if ← acceptKw "var" then pure .var
  else if ← acceptKw "ref" then pure .ref
  else pure .plain

/-- How a `for` binds the pattern `bound`, and the pattern, where a `var` of its
own in front of the whole pattern counts as the one after `for`. -/
def ownBinding (b : LoopBinding) : Expr → LoopBinding × Expr
  | .call "$var" [p] => (.var, p)
  | p => (b, p)

/-- The variable that a `for` which binds the pattern `bound` as `b` says gives
each element, and the statements that take the element apart, a tuple held by
the hidden variable `h`, or that store it into a place that exists already. -/
def loopTarget (b : LoopBinding) (bound : Expr) (h : Name := unpackName) : Name × List Stmt :=
  match bound with
  | .place (.var x) => (x, [])
  | .place p => (targetName, [.assign p (.place (.var targetName))])
  | .call _ ps => (h, unpackInto (if b == .var then .var else .ref) unpackDepth h ps)
  | _ => ("_", [])

/-- The names that the statements `ss` of a line bind, the last first. -/
def boundIn (ss : List Stmt) : List Name :=
  ss.reverse.filterMap fun
    | .decl x .. | .refDecl x _ => some x
    | _ => none

end MojoGrimoire.Parse
