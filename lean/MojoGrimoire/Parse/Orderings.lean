import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.AtomicRules
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Check.NumberCalls

/-!
The parsing of the orderings of atomic operations (#2069): `a.load[ordering =
Ordering.acquire]()` and `fence[Ordering.release]()`.

An ordering that is written as a member of `Ordering` is read as its number.
Any other is an expression whose value the compile-time pass finds
(`orderingMark`, #1906).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Reads the value of an ordering with `value`: `Ordering.acquire`, or `.acquire`
where the name of the parameter says what it is, as a number, and any other expression
marked (`orderingMark`). -/
def orderingValue (value : P Expr) : P Expr := do
  let ends : P Bool := do pure ((← atSym "]") || (← atSym ","))
  let written : P Expr := do
    if !(← atSym ".") then expectKw "Ordering"
    expectSym "."
    let some (.ident x) ← peek | fail "expected the name of an ordering"
    let _ ← next
    let some k := orderings.lookup x | return .place (.field (.var "Ordering") x)
    return .int k
  let st ← get
  match (do let e ← written; if ← ends then pure e else fail "").run st with
  | .ok (.int k, st) => do set st; pure (.int k)
  | .ok (e, st) => do set st; pure (.call orderingMark [e])
  | .error _ =>
    let e ← value
    unless ← ends do fail "expected `]`"
    -- The empty text fits no operation (`orderingArguments`).
    pure (if e == .str "" then e else .call orderingMark [e])

/-- The parameters in brackets of the operation `m` of an `Atomic`, by their names. -/
def orderingParams (m : Name) : List Name :=
  if m == "compare_exchange" then ["success_ordering", "failure_ordering", "weak"] else ["ordering"]

/-- Whether the parameters in brackets of the operation `m` of an `Atomic` come next: a
name of one and `=`. The name `ordering` is none of `compare_exchange`, whose call
then fits no form of it. -/
def orderingNext (m : Name) : P Bool := do
  if !(atomicOperations.contains m && (← atSym "[")) then return false
  let some (.ident x) ← peek2 | return false
  pure (((← get).toks.drop 2).head?.map (·.tok) == some (.sym "=") && ("ordering" :: orderingParams m).contains x)

/-- Reads the parameters in brackets after the operation `m` of an `Atomic`, or after `fence`, and
gives its orderings: for `compare_exchange`, that of a value which is exchanged and that of
one which is not (#2069). A comparison may be `weak`: one machine that never lets such
a comparison fail for no reason is as good as any other. A parameter of another name or a
`weak` that is no truth value gives a text, which fits no operation. -/
def orderingArguments (m : Name) (value : P Expr) : P (List Expr) := do
  expectSym "["
  let names := if m == "fence" then ["ordering"] else orderingParams m
  let mut found : List (Name × Expr) := []
  let mut fits := true
  for _ in [0, 1, 2] do
    if ← atSym "]" then break
    let named := match ← peek, ← peek2 with
      | some (.ident x), some (.sym "=") => some x
      | _, _ => none
    let x ← match named with
      | some x => let _ ← next; let _ ← next; pure x
      | none => if m == "fence" && found.isEmpty then pure "ordering" else fail "expected the name of a parameter"
    if (found.lookup x).isSome then fail s!"the parameter `{x}` twice"
    if x == "weak" then
      let e ← value
      if !(e matches .bool _) then fits := false
      found := (x, e) :: found
    else if x == "scope" && m == "fence" then
      let e ← value
      if !(e matches .str _) then fail "the scope of a `fence`"
      found := (x, e) :: found
    else
      if !names.contains x then fits := false
      found := (x, ← orderingValue value) :: found
    unless ← acceptSym "," do break
  expectSym "]"
  if m == "compare_exchange" && [some (.int 2), some (.int 3)].contains (found.lookup "failure_ordering") then
    fail "outside the subset: a comparison that fails and releases"
  let of (x : Name) : Expr := if fits then (found.lookup x).getD (.int 4) else .str ""
  pure (if m == "compare_exchange" then [of "success_ordering", of "failure_ordering"] else [of "ordering"])

/-- Whether the name `x`, which comes next, is `fence` of the library. -/
def fenceNext (x : Name) : P Bool := do
  pure (x == "fence" && (← get).imports.contains x && !(← get).locals.contains x)

/-- Reads `fence[Ordering.x]()`, whose callee is a function of numbers, with
its ordering read by `value`. -/
def fenceCall (value : P Expr) : P Expr := do
  let _ ← next
  let ks ← if ← atSym "[" then orderingArguments "fence" value else pure [.int 4]
  if ks == [.int 0] then fail "outside the subset: `fence` with the ordering `relaxed`"
  expectSym "("
  if ← acceptSym ")" then return .call (numberCallee "fence" (.int .int)) ks
  -- No form of it takes an argument.
  let e ← value
  expectSym ")"
  pure (.call (numberCallee "fence" (.int .int)) (ks ++ [e]))

end MojoGrimoire.Parse
