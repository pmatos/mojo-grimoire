import MojoGrimoire.Comptime.Statement
import MojoGrimoire.Comptime.Lookups
import MojoGrimoire.Comptime.RepeatedNames
import MojoGrimoire.Comptime.ClaimedViews

/-!
The statements of a program with their compile-time code replaced by plain
statements that are valid just when it is, in a body that is checked as it is
declared, for all values of its parameters.

No value is computed. A constant, a parameter and a condition that are not
known stand as values of their types, so both branches of a `comptime if` can
be taken, as in an `if` of the running program. The branch that a claim
chooses may use the claim (`MojoGrimoire.Comptime.proved?`), and what follows
a `comptime assert` may too. A `comptime for` is a loop that may end at any
round (`tests/sweep/comptime-if/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the body being read is of a file that the main one imports. There,
a constant of a function is checked only when something uses it. -/
def inOtherFile : M Bool := do
  let st ← get
  pure ((st.reading.head?.bind (·.owner st.out)).any (ofOtherFile st.source.mark))

/-- What a `comptime for` over `e` gives its variable at each round, and what
checks `e`. -/
def visitedType (r : Reader) (sc : Scope) (e : Expr) : M Ty := do
  let sc := { sc with static := true }
  if let .call "range" args := e then
    if (sc.names.lookup "range").isNone then
      for a in ← rangeBounds sc args do
        let _ ← r.meaning sc .int a
      return .int
  if let some (q, .types ..) ← heldBy? r sc e then reject sc (.missingMethod (.struct (placeRoot q)) "__iter__")
  match ← r.meaning sc .unknown e with
  | .value _ (.list u) | .value _ (.array u _) => pure u
  | .value _ .unknown => pure .int
  | .value _ t => reject sc (.missingMethod t "__iter__")
  | _ => reject sc (.missingMethod .unknown "__iter__")

/-- Reads a statement of compile-time code, and one that such code around it
may decide; nothing for any other. -/
def declaredStep (r : Reader) (sc : Scope) (s : Stmt) : M (Option Read) := do
  let static : Scope := { sc with static := true }
  let goOn (out : List Stmt) (facts : List Claim := []) : M (Option Read) := do
    let after := out.foldl Scope.after sc
    let after ← if facts.isEmpty then pure after else withFacts r after facts
    pure (some { out, scope := after })
  let branch (facts : List Claim) (around : List Stmt → Stmt) (ss : List Stmt) : M (List Stmt) := do
    let ss ← r.block (← withFacts r (sc.inside around) facts) ss
    pure (if ss.isEmpty then [.pass] else ss)
  match s with
  | .decl x t init =>
    if let some c := constName? x then
      let ms ← localConstant sc c t init
      let after := { sc with names := ms ++ sc.names }
      if let some (h, e) := init.bind localFamily? then
        return some { out := ← familyChecks r sc h e, scope := after }
      if let some e := init then checkUnpacked r static c e
      unless ← inOtherFile do
        let st ← get
        let place := (st.reading.head?.map (·.place st.out)).getD ""
        for (_, m) in ms do setTurn (← checkerOf r sc m) (.unused place)
      let error ← init.elim (pure none) (askedFunction? r static)
      return some { out := error.toList.map .discard, scope := after }
    if (← get).own.contains x then return ← goOn [← errorStmt (.duplicate x)]
    -- No value has the type of all literals, but `3` becomes a `FloatLiteral` (#1946).
    if let (some e, some l) := (init, literalsIn? (← get).source t) then
      if (convertedLiteral? l e).isNone then return ← goOn [.discard (← r.expr sc e), ← errorStmt (.typeMismatch t .unknown)]
    pure none
  | .expr (.call "$ctassert" (c :: message)) => do
    let c ← r.expr static c
    for m in message do
      if (literalText? m).isNone then
        match ← r.meaning static .unknown m with
        | .value _ t => if t != .string && t != staticString then reject sc (.typeMismatch .string t)
        | _ => reject sc (.typeMismatch .string .unknown)
    let claim ← conditionClaim c
    let stop : List Stmt := if claim matches .truth false then stubBody else []
    goOn (.ifElse c [.pass] [] :: stop) [claim]
  | .ifElse (.call "$at" [.int n, .call "$ctif" [c]]) a b => do
    let c ← r.expr static c
    let claim ← conditionClaim c
    let known := (norm (← get).table false (joinChains c)).truth?
    decide_ (some n.toNat) known
    if known.isSome && !(c matches .bool _) then addExtra (.discard c)
    let marks ← if known.isSome then armMarks r sc [a, b] else pure []
    let head : Expr := known.elim c .bool
    let a ← branch [claim] (fun rest => .ifElse head rest []) a
    let b ← if b.isEmpty then pure [] else branch [claim.otherwise] (fun rest => .ifElse head [.pass] rest) b
    if let some k := known then
      let st ← get
      let place := (st.reading.head?.map (·.place st.out)).getD ""
      set { st with unchosen := (place, if k then b else a) :: st.unchosen }
    goOn (marks ++ [.ifElse head a b])
  -- What an `else` block returns does not end a function: the loop might.
  | .ifElse (.call "$else" []) [loop@(.whileLoop (.call "$ctfor" _) _)] b => do
    unless ends 100 b do return none
    let again ← symbolFor (.other s!"rounds {(← get).fresh}") .bool
    modify fun st => { st with fresh := st.fresh + 1 }
    let a ← branch [] (fun rest => .ifElse again rest []) [loop]
    let b ← branch [] (fun rest => .ifElse again rest []) b
    goOn (a ++ [.ifElse again b []])
  | .ifElse c a b => do
    let (n, c) := numberOf c
    if let .call f _ := c then if f.startsWith "$" && f != condCall then return none
    let c' ← r.expr sc c
    let st ← get
    decide_ n (norm st.table true c').truth?
    let known := if c matches .bool _ | .int _ then none else (norm st.table true c').truth?
    if known.isSome then addExtra (.discard c')
    let head : Expr := known.elim c' .bool
    let a ← branch [] (fun rest => .ifElse head rest []) a
    let b ← if b.isEmpty then pure [] else branch [] (fun rest => .ifElse head [.pass] rest) b
    goOn [.ifElse head a b]
  | .whileLoop (.call "$ctfor" [source]) (.decl x _ _ :: body) => do
    let u ← visitedType r sc source
    let n := (← get).fresh
    modify fun st => { st with fresh := n + 1 }
    let value ← symbolFor (unknownNorm u s!"{x}'{n}") u
    let again ← symbolFor (.other s!"another round {n}") .bool
    let inner := sc.inside fun rest => .whileLoop again rest
    let body ← r.block { inner with names := (x, .value value u) :: inner.names } body
    goOn [.whileLoop again (if body.isEmpty then [.pass] else body)]
  | _ => pure none

/-- The statements `ss` of a block, where one that declares again a constant
of `seen`, or a constant with the name of a variable of `seen`, stands for that
error, after the value of a variable, which the name of a pattern has none of, and after
the other names that take the same tuple apart. Each name of `seen` tells whether
it is a constant. -/
def repeatsIn (seen : List (Name × Bool)) : List Stmt → M (List Stmt)
  | [] => pure []
  | s :: ss => do
    let names : List (Name × Bool) := match s with
      | .decl x .. => match constName? x with
        | some c => (c.splitOn ", ").map (·, true)
        | none => [(x, false)]
      | .refDecl x _ => [(x, false)]
      | _ => []
    let own : List Stmt := if (binderOf? s).isSome then [] else match s with
      | .decl x _ (some e) => if (constName? x).isSome then [] else [.discard e]
      | .refDecl _ e => [.discard e]
      | _ => []
    let twice (x : Name) (c : Bool) := (c && (names.filter (·.1 == x)).length > 1) ||
      seen.any fun (y, d) => x == y && (c || d)
    let rest ← repeatsIn (names ++ seen) ss
    match names.find? fun (x, c) => twice x c with
      | some (x, c) =>
        let (parts, rest) := rest.span fun s => (stmtPart? s).isSome
        -- The check of a variable that is declared again knows which errors of its value come first.
        if !c && !own.isEmpty && parts.isEmpty && (stmtPart? s).isNone && s matches .decl .. then return .decl x .int none :: s :: rest
        pure (own ++ parts ++ (← errorStmt (.duplicate x)) :: rest)
      | none => pure (s :: rest)

/-- The statements `ss` of a block with the errors of `repeatsIn`. The variable
of a loop counts as declared in the block of the loop, as a constant in a
`comptime for`. -/
def withRepeats (seen : List (Name × Bool)) (ss : List Stmt) : M (List Stmt) := do
  (← repeatsIn seen ss).mapM fun
    | .whileLoop c (s@(.decl x ..) :: body) | .whileLoop c (s@(.refDecl x _) :: body) =>
      return .whileLoop c (s :: (← repeatsIn [(x, c matches .call "$ctfor" _)] body))
    | s => pure s

/-- The names that the block of the scope `sc` has before its first statement,
none of them a constant: the parameters, those in brackets too, where the block
is the body of a function. -/
def blockNames (sc : Scope) : M (List (Name × Bool)) := do
  let own := (← get).own
  let names := if sc.wrap [.pass] matches [.pass] then sc.within.params.map (·.name) ++ own else []
  pure (names.map (·, false))

/-- Declares the check that no constant of the file has the name of an earlier
declaration, nor an earlier constant that of a declaration, and that none is
named `std`. -/
def repeatedConstants : M Unit := do
  let source := (← get).source
  let constants := source.constants.filter (·.owner.isNone)
  let named (n : Nat) : List Name := constants.flatMap fun c => if c.before == n then c.name.splitOn ", " else []
  let mut seen : List (Name × Bool) := [("std", false)]
  for (d, n) in (source.order.map some ++ [none]).zipIdx do
    let decl := match d with
      | some (.func i) => source.funs[i]?.map FunDecl.name
      | some (.struct i _) => source.structs[i]?.map StructDecl.name
      | none => none
    for (x, constant) in (named n).map (·, true) ++ decl.toList.map (·, false) do
      if seen.any fun (y, c) => x == y && (c || constant) then
        let _ ← declareCheck x .repeated [← errorStmt (.duplicate x)]
        return
      seen := (x, constant) :: seen

/-- Reads the statements of a block that is checked as it is declared. Each
error stands where its statement does, that of a target in its place in the pattern, and
what follows a `return` is read too. -/
def declaredBlock (r : Reader) : Scope → List Stmt → M (List Stmt)
  | _, [] => pure []
  | sc, s :: rest => do
    readOperations r
    if let some chain ← matchOfType? r sc s then return ← r.block sc (chain ++ rest)
    let before ← takeExtra
    let step (sc : Scope) (s : Stmt) : M Read := do
      refuseMisfit r sc s
      noteStatement r sc s
      match ← declaredStep r sc s with
      | some read => pure read
      | none => stmtStep r sc s
    let (read, places) ← withPlaces <| caught (withMembers r step sc s)
      fun e => do
        let error ← errorStmt e
        let bound ← match s with
          | .decl x .. | .refDecl x _ => pure [x]
          -- The functions after it in this body are checked before the body.
          | .ifElse (.call "$def" _) .. => do
            addHeadCopy sc [error]
            pure []
          | _ => pure []
        let out := match s, patternOwner? s, error with
          | .assign _ v, some _, .expr e => .assign (.deref "" e) v
          | _, _, error => error
        pure { out := [out], scope := sc.dynamics bound }
    let extra ← takeExtra
    let mark ← if read.scope.facts == sc.facts then pure [] else markClaims read.scope
    let after ← declaredBlock r read.scope rest
    if (patternOwner? s).isNone then return before ++ extra ++ places ++ read.out ++ mark ++ after
    -- The statements of a pattern stay together: what its targets need is checked after them.
    let (parts, after) := patternSplit (read.out ++ mark ++ after)
    pure (parts ++ before ++ extra ++ places ++ after)

/-- The claims that hold in the types of a signature: `facts`, and those of its
own `where` in `sig`, the signature of the declaration `key` (`names` are in scope). One with an
error tells nothing here, since the check of the declaration reports it. -/
def signatureFacts (r : Reader) (key : Name) (names : List (Name × Meaning)) (sig : CtSig)
    (facts : List Claim := []) : M (List Claim) := do
  if sig.claims.isEmpty then return facts
  let sc : Scope := { names, within := declScope key, static := true, facts }
  let extra := (← get).extra
  let claims ← sig.claims.mapM fun c =>
    caught (seeing key do pure [← conditionClaim (← r.expr sc c)]) fun _ => pure []
  modify fun st => { st with extra }
  pure (← withFacts r sc claims.flatten).facts

end MojoGrimoire.Comptime
