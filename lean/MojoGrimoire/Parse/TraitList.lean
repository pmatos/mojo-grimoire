import MojoGrimoire.Parse.FileScope

/-!
The parsing of the list of traits after a struct's name: compositions of
traits, and the traits that the struct opts out of with `not` (#2051).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A nonempty composition of traits joined by `&`. Parentheses group
another composition. Accumulate names in reverse order, including across
groups, so that each name is added once (#862). -/
def traitComposition : Nat → List Name → P (List Name)
  | 0, _ => fail "too many conformances"
  | n + 1, ns => do
    let names ← if ← atKw "def" then do pure ((← boundName n) :: ns)
      else if ← acceptSym "(" then do
        let group ← traitComposition n ns
        expectSym ")"
        pure group
      else pure ((← name) :: ns)
    if ← acceptSym "&" then traitComposition n names else pure names

/-- The message after a trait in a struct's list, as the entry holds it
(`MojoGrimoire.Core.optedOut`): `0` stands for one that is no string literal. -/
def entryMessageText (n : Nat) : P String := do
  match ← expr n with
  | .str s => pure (Print.stringText s)
  | _ => pure "0"

/-- One entry of a struct's list of traits, added to the entries `ns` before
it, the last first: a composition, or `not` before one, which opts the struct
out of its traits and may have a message after `else` (#2051). An entry that
no list may hold is kept for the check of the list. -/
def traitEntry (n : Nat) (ns : List Name) : P (List Name) := do
  if ← acceptKw "not" then
    let again ← acceptKw "not"
    let group ← traitComposition n []
    let rest ← if ← acceptKw "else" then (" else " ++ ·) <$> entryMessageText n
      else if ← acceptKw "where" then do let _ ← expr n; pure " where True"
      else pure ""
    return group.map (fun k => (if again then "not not " else "not ") ++ k ++ rest) ++ ns
  let names ← traitComposition n ns
  if ← acceptKw "else" then
    let _ ← entryMessageText n
    return match names with
      | k :: names => (k ++ " else \"\"") :: names
      | [] => []
  pure names

/-- The conformances of a struct after its opening parenthesis. The outer
list may be empty or have a trailing comma. A comma separates compositions,
so it cannot stand for a missing operand of `&`. -/
def conformances : Nat → List Name → P (List Name)
  | 0, _ => fail "too many conformances"
  | n + 1, ns => do
    if ← acceptSym ")" then return ns.reverse
    let names ← traitEntry n ns
    if ← acceptSym "," then conformances n names else
      expectSym ")"
      pure names.reverse

end MojoGrimoire.Parse
