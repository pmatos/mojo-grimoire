import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Parse.Patterns

/-!
The syntax of a list comprehension (#1826).

`[e for x in xs if c]` is read as its clauses around the element
(`MojoGrimoire.Core.listCompCall`). The element stands before the clauses
that bind its names, so it is read once more after them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the clauses of a comprehension, whose iterables and conditions
`operand` reads: what they make of the element, and the names that they
bind. A clause sees the names of those before it. -/
def compClauses (operand : P Expr) : Nat → P ((Expr → Expr) × List Name)
  | 0 => fail "a comprehension too long"
  | n + 1 => do
    if ← acceptKw "for" then
      let b ← loopKeyword
      let bound ← namePattern (fail "outside the subset: a comprehension that stores into a place") (fun _ => false) n
      expectKw "in"
      let source ← operand
      let (b, bound) := ownBinding b bound
      let (x, parts) := loopTarget b bound
      let names := x :: boundIn parts
      let (rest, inner) ← withLocals names (compClauses operand n)
      pure (fun e => .call b.header [bound, source, rest e], inner ++ names)
    else if ← acceptKw "if" then
      let c ← operand
      let (rest, names) ← compClauses operand n
      pure (fun e => .call whenCall [c, rest e], names)
    else pure (id, [])

/-- Whether a `for` follows the first element of the list whose tokens after
its `[` these are, with `depth` brackets open in the element. -/
def startsComprehension : Nat → List Token → Bool
  | _, [] => false
  | depth, t :: ts =>
    if depth == 0 && t.tok == .ident "for" then true
    else if depth == 0 && [.sym ",", .sym "]"].contains t.tok then false
    else if [.sym "[", .sym "(", .sym "{"].contains t.tok then startsComprehension (depth + 1) ts
    else if [.sym "]", .sym ")", .sym "}"].contains t.tok then startsComprehension (depth - 1) ts
    else startsComprehension depth ts

/-- Reads the comprehension that starts at the `[` ahead, if one does: its
element as `element` reads it, its iterables and conditions as `operand`
does. -/
def comprehension? (element operand : P Expr) (fuel : Nat) : P (Option Expr) := do
  unless startsComprehension 0 ((← get).toks.drop 1) do return none
  expectSym "["
  let start := (← get).toks
  let _ ← element
  let (clauses, names) ← compClauses operand fuel
  expectSym "]"
  let after := (← get).toks
  modify fun st => { st with toks := start }
  let e ← withLocals names element
  modify fun st => { st with toks := after }
  return some (.call listCompCall [clauses (.call elementCall [e])])

end MojoGrimoire.Parse
