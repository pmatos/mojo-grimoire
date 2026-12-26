import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Parse.Patterns

/-!
The syntax of a comprehension (#1826).

`[e for x in xs if c]`, `{e for x in xs}` and `{k: v for x in xs}` are read as
their clauses around the element, or the key and the value
(`MojoGrimoire.Core.compCall`). These stand before the clauses that bind their
names, so they are read once more after them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The callee of a target of a comprehension that finds no place (`placelessTarget?`). -/
def placelessCall : Name := "$noplace"

mutual
/-- The first part of the target `e` of a comprehension that finds no place. -/
def placelessTarget? : Expr → Option Expr
  | .call "$noplace" [e] => some e
  | .call _ ps => placelessPart? ps
  | _ => none

/-- `placelessTarget?` for the first of the parts `ps` that has one. -/
def placelessPart? : List Expr → Option Expr
  | [] => none
  | p :: ps => (placelessTarget? p).or (placelessPart? ps)
end

/-- What a comprehension makes of an element that it would store into `e`, which finds
no place: `e` is read as a value, and then the program is rejected. -/
def storedNowhere (e : Expr) : Expr :=
  .list (Check.indexErrorType (.immutablePlace (.var "_"))) [e]

/-- Reads the clauses of a comprehension, whose targets `target` reads where they are no
names, but places such as `a[0]`, and whose iterables and conditions `operand` reads: what they make of the element, and the names that they
bind. A clause sees the names of those before it. -/
def compClauses (target operand : P Expr) : Nat → P ((Expr → Expr) × List Name)
  | 0 => fail "a comprehension too long"
  | n + 1 => do
    if ← acceptKw "for" then
      let b ← loopKeyword
      let stores (kept : Bool) : P Expr := do
        let e ← target
        unless e matches .place _ do return .call placelessCall [e]
        if kept then return .place (← targetPlace true e)
        fail "outside the subset: a list pattern of a comprehension that stores into a place"
      let bound ← namePattern (stores true) (stores true) (stores false) (fun _ => false) n
      expectKw "in"
      let source ← operand
      let wrong? := placelessTarget? bound
      let (b, bound) := ownBinding b (if wrong?.isSome then .place (.var "_") else bound)
      let (x, parts) := loopTarget b bound
      let names := x :: boundIn parts
      let (rest, inner) ← withLocals names (compClauses target operand n)
      pure (fun e => .call b.header [bound, source, wrong?.elim (rest e) (.call elementCall [storedNowhere ·])], inner ++ names)
    else if ← acceptKw "if" then
      let c ← operand
      let (rest, names) ← compClauses target operand n
      pure (fun e => .call whenCall [c, rest e], names)
    else pure (id, [])

/-- Whether a `for` follows the first element in the brackets or the braces whose
tokens after the first these are, with `depth` brackets open in the element. -/
def startsComprehension : Nat → List Token → Bool
  | _, [] => false
  | depth, t :: ts =>
    if depth == 0 && t.tok == .ident "for" then true
    else if depth == 0 && [.sym ",", .sym "]", .sym "}"].contains t.tok then false
    else if [.sym "[", .sym "(", .sym "{"].contains t.tok then startsComprehension (depth + 1) ts
    else if [.sym "]", .sym ")", .sym "}"].contains t.tok then startsComprehension (depth - 1) ts
    else startsComprehension depth ts

/-- Reads what a comprehension makes in each round, with what `element` reads
and in braces if `braced` is set: an element, or a key and a value. -/
def compEnd (element : P Expr) (braced : Bool) : P Expr := do
  let e ← element
  if !braced then return .call elementCall [e]
  if ← acceptSym ":" then return .call pairCall [e, ← element]
  return .call memberCall [e]

/-- Reads the comprehension that starts at the `[` or the `{` ahead, if one
does: its element as `element` reads it, its targets that are no names as `target`
does, places such as `a[0]` among them, and its iterables and conditions as `operand` does. -/
def comprehension? (element target operand : P Expr) (fuel : Nat) : P (Option Expr) := do
  unless startsComprehension 0 ((← get).toks.drop 1) do return none
  let braced := (← next) == .sym "{"
  let start := (← get).toks
  let _ ← compEnd element braced
  let (clauses, names) ← compClauses target operand fuel
  expectSym (if braced then "}" else "]")
  let after := (← get).toks
  modify fun st => { st with toks := start }
  let e ← withLocals names (compEnd element braced)
  modify fun st => { st with toks := after }
  return some (.call compCall [clauses e])

end MojoGrimoire.Parse
