import MojoGrimoire.Parse.CaseMember
import MojoGrimoire.Parse.ListedParts

/-!
The parsing of the parts of a struct that `MojoGrimoire.Parse.Stmt` puts
together: the traits in its head, each with its condition, those that the struct
opts out of with `not` (#2051), and the members that share a line, fields and `pass`, with their docstrings.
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
it, the last first, and to those with a condition, `cs`: a composition, which
the struct may have only `where` a condition holds (#1945), or `not` before one, which opts
the struct out of its traits and may have a message after `else` (#2051). An entry that
no list may hold is kept for the check of the list. -/
def traitEntry (n : Nat) (ns : List Name) (cs : List (Name × Expr)) : P (List Name × List (Name × Expr)) := do
  if ← acceptKw "not" then
    let again ← acceptKw "not"
    let group ← traitComposition n []
    let rest ← if ← acceptKw "else" then (" else " ++ ·) <$> entryMessageText n
      else if ← acceptKw "where" then do let _ ← expr n; pure " where True"
      else pure ""
    return (group.map (fun k => (if again then "not not " else "not ") ++ k ++ rest) ++ ns, cs)
  let names ← traitComposition n []
  if let c :: _ := ← ctClaims n then return (ns, cs ++ names.reverse.map (·, c))
  if ← acceptKw "else" then
    let _ ← entryMessageText n
    return match names with
      | k :: names => ((k ++ " else \"\"") :: names ++ ns, cs)
      | [] => (ns, cs)
  pure (names ++ ns, cs)

/-- An entry of a struct's list of traits that is no combination of names (#1596): a
type with arguments, or a value, kept as `MojoGrimoire.Core.spelledName` says. A
type is read first: brackets, but no call. A tuple is an error whatever it
holds, so it keeps no names. -/
def writtenEntry (n : Nat) : P Name := do
  let opted ← acceptKw "not"
  let start := (← get).toks
  let read (st : PState) : List Tok := (start.take (start.length - st.toks.length)).map (·.tok)
  let entry (mark : String) (st : PState) (names : List Name) : Name :=
    (if opted then "not " else "") ++ spelledName mark names (writtenText (read st))
  let ended (st : PState) : Bool := st.toks.head?.any fun t => t.tok == .sym "," || t.tok == .sym ")"
  if let .ok (_, st) := (annotation n).run (← get) then
    let ts := read st
    let calls := (ts.zip (ts.drop 1)).any fun (a, b) => b == .sym "(" && endsValue a
    if ended st && ts.contains (.sym "[") && !calls then
      set st
      return entry listedTypeMark st (writtenWords ts)
  let e ← expr n
  unless ended (← get) do fail "expected `)`"
  let st ← get
  return entry valueMark st (if e matches .call "$tuple" _ then [] else writtenWords (read st))

/-- An entry with an operator that does not only join traits (#1596), if one stands here: its parts, each
operand before its operator (`listedParts`), the names it uses and its text. -/
def operatorEntry? (n : Nat) : P (Option Name) := do
  let opted ← acceptKw "not"
  let st ← get
  -- A second `not` is an error of the entry, not an operator.
  if opted && st.toks.head?.any (·.tok == .ident "not") then return none
  let .ok (e, after) := (expr n).run st | return none
  unless after.toks.head?.any fun t => t.tok == .sym "," || t.tok == .sym ")" do return none
  let some parts := listedParts st.noTraits e | return none
  unless ← joinsNoTraits parts do return none
  set after
  let read := (st.toks.take (st.toks.length - after.toks.length)).map (·.tok)
  let names := (writtenWords read).filter fun x => !parts.contains (.name x) && !st.noTraits.any (·.1 == x)
  return some ((if opted then "not " else "") ++ operatorEntry names (parts.map (·.spelled)) (writtenText read))

/-- The conformances of a struct after its opening parenthesis, and those that
it has only under a condition, each with it. The outer
list may be empty or have a trailing comma. A comma separates compositions,
so it cannot stand for a missing operand of `&`. -/
def conformances : Nat → List Name → List (Name × Expr) → P (List Name × List (Name × Expr))
  | 0, _, _ => fail "too many conformances"
  | n + 1, ns, cs => do
    if ← acceptSym ")" then return (ns.reverse, cs)
    let (ns, cs) ← if let .ok (some entry, st) := (operatorEntry? n).run (← get) then do set st; pure (entry :: ns, cs) else
      match (traitEntry n ns cs).run (← get) with
      | .ok (entry, st) =>
        if st.toks.head?.any fun t => t.tok == .sym "," || t.tok == .sym ")" then do set st; pure entry
        else try pure ((← writtenEntry n) :: ns, cs) catch _ => do set st; pure entry
      | .error err => try pure ((← writtenEntry n) :: ns, cs) catch _ => throw err
    if ← acceptSym "," then conformances n ns cs else
      expectSym ")"
      pure (ns.reverse, cs)

/-- `conformances` of a struct with the parameters `params`, whose names are no traits:
each stands for a type of its own, which has no operator. -/
def structConformances (fuel : Nat) (params : List Name) : P (List Name × List (Name × Expr)) := do
  let others := (← get).noTraits
  modify fun st => { st with noTraits := params.map (fun x => (x, some x)) ++ others }
  let r ← conformances fuel [] []
  modify fun st => { st with noTraits := others }
  pure r

/-- The state `st` with the destructor of the struct `s` just recorded
given `self` alone as its parameter: the later passes check its body with
`self` alone in scope, whatever its parameters. -/
def PState.deinitScope (s : Name) (st : PState) : PState :=
  match st.bodies with
  | (d, ls) :: rest =>
    { st with bodies :=
        ({ d with decl := { d.decl with params := [⟨.deinit, "self", .struct s⟩] } }, ls) :: rest }
  | [] => st

/-- Reads the end of a field or a `pass` of a struct, where another
member on the same line, after a `;`, must be a field or `pass` too, and
says whether one follows. -/
def memberEnd : P Bool := do
  let more ← lineEnd
  if more then
    let case := (← get).caseType.isSome && (← atKw "case")
    unless case || (← atKw "var") || (← atKw "pass") || (← atSym "...") do fail "expected a field or `pass` after `;`"
  pure more

/-- Skips the docstring of a field or a case: a string literal alone on the
line after it. -/
def memberDocstring : P Unit := do
  if let (some .newline, some (.str _), some .newline) := (← peek, ← peek2, ← peek3) then
    let _ ← next
    let _ ← next
    if (← peek2) == some (.sym ";") then let _ ← next

/-- Reads a field or a `pass` of a struct, after the members `ms` of `sd`,
and, when `docs` holds, the field's docstring: a string literal alone on
the line after it, which leaves that line's end to `memberEnd` (#939). A
string literal there is a bare expression. -/
def simpleMember (docs : Bool) (n : Nat) (sd : StructDecl) (ms : List Member) :
    P (StructDecl × List Member) := do
  match ← peek with
  | some (.ident "pass") | some (.sym "...") => let _ ← next; pure (sd, ms)
  | some (.ident "case") =>
    let r ← caseMember n sd ms
    if docs then memberDocstring
    pure r
  | some (.ident "var") =>
    let _ ← next
    let f ← nonDiscardName
    expectSym ":"
    let t ← annotation n
    if (MojoGrimoire.Check.originParts t).any (!isOpenRoot ·.root) then fail "a struct field that holds a pointer"
    if docs then memberDocstring
    pure ({ sd with fields := sd.fields ++ [(f, t)] }, ms ++ [.field sd.fields.length])
  | some (.str _) => fail "bare expressions must not appear within structs"
  | _ => fail "expected a field or a method"

/-- Reads the members of a struct's body on the line of its `:`: fields and
`pass` that `;` joins (#925). -/
def lineMembers : Nat → StructDecl → List Member → P (StructDecl × List Member)
  | 0, _, _ => fail "a struct too long"
  | n + 1, sd, ms => do
    let (sd, ms) ← simpleMember false n sd ms
    if ← memberEnd then lineMembers n sd ms else pure (sd, ms)

end MojoGrimoire.Parse
