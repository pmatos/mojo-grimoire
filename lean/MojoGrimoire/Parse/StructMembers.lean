import MojoGrimoire.Parse.CaseMember

/-!
The parsing of the parts of a struct that `MojoGrimoire.Parse.Stmt` puts
together: the traits in its head, each with its condition, and the members
that share a line, fields and `pass`, with their docstrings.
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

/-- The conformances of a struct after its opening parenthesis. The outer
list may be empty or have a trailing comma. A comma separates compositions,
so it cannot stand for a missing operand of `&`. Those before `where c` hold
under the condition `c`, and `not K` is `K where False` (#1945). -/
def conformances : Nat → List Name → List (Name × Expr) → P (List Name × List (Name × Expr))
  | 0, _, _ => fail "too many conformances"
  | n + 1, ns, cs => do
    if ← acceptSym ")" then return (ns.reverse, cs)
    let denied ← acceptKw "not"
    let names := (← traitComposition n []).reverse
    let condition ← if denied then pure [.bool false] else ctClaims n
    if denied then
      if ← acceptKw "else" then let _ ← expr n
    let (ns, cs) := match condition with
      | c :: _ => (ns, cs ++ names.map (·, c))
      | [] => (names.reverse ++ ns, cs)
    if ← acceptSym "," then conformances n ns cs else
      expectSym ")"
      pure (ns.reverse, cs)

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
