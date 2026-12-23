import MojoGrimoire.Comptime.Statement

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

/-- Lets the archetype `a` of a type parameter be used as one with the trait
`k` too, which a claim gives it. -/
def widen (a k : Name) : M Unit := do
  let st ← get
  if st.widened.contains (a, k) then return
  let i := st.out.structs.findIdx (·.name == a)
  let some sd := st.out.structs[i]? | return
  let bounds := sd.conformances ++ [k]
  let wide := { boundedType st.out "" "" bounds with name := a }
  let methods := (boundMethods st.out a bounds)
  set { st with
    widened := (a, k) :: st.widened
    out := { st.out with structs := st.out.structs.set i { wide with methods, required := methods.map fun (fd : FunDecl) => fd.name } } }

/-- The scope `sc` where the claims `cs` are known too. -/
def withFacts (sc : Scope) (cs : List Claim) : M Scope := do
  let facts := knownClaims (sc.facts ++ cs)
  for (key, a, k) in (← get).conforms do
    if facts.contains (.fact key) then widen a k
  pure { sc with facts }

/-- A statement that stands for the error `e`. -/
def errorStmt (e : CheckError) : M Stmt := do pure (.expr (.call (← marked e) []))

/-- The claim that the condition `c`, which names nothing of compile-time
code any more, makes. A chain of comparisons claims each of them. -/
def conditionClaim (c : Expr) : M Claim := do pure (claimOf (← get).table (joinChains c))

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
      for a in args do
        let _ ← r.meaning sc .int a
      return .int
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
    let after ← if facts.isEmpty then pure after else withFacts after facts
    pure (some { out, scope := after })
  let branch (facts : List Claim) (around : List Stmt → Stmt) (ss : List Stmt) : M (List Stmt) := do
    let ss ← r.block (← withFacts (sc.inside around) facts) ss
    pure (if ss.isEmpty then [.pass] else ss)
  match s with
  | .decl x t init =>
    if let some c := constName? x then
      let n := (← get).fresh
      modify fun st => { st with fresh := n + 1 }
      let ms := constMeanings s!"${n}." sc.names sc.within sc.wrap c t (init.getD (.bool false))
      unless ← inOtherFile do
        let st ← get
        let place := (st.reading.head?.map (·.place st.out)).getD ""
        for (_, m) in ms do setTurn (← checkerOf r sc m) (.unused place)
      return some { out := [], scope := { sc with names := ms ++ sc.names } }
    if (← get).own.contains x then return ← goOn [← errorStmt (.duplicate x)]
    pure none
  | .expr (.call "$ctassert" (c :: message)) => do
    let c ← r.expr static c
    for m in message do
      if (literalText? m).isNone then
        match ← r.meaning static .unknown m with
        | .value _ t => if t != .string && t != staticString then reject sc (.typeMismatch .string t)
        | _ => reject sc (.typeMismatch .string .unknown)
    let claim ← conditionClaim c
    let stop : List Stmt := if claim matches .truth false then [.whileLoop (.bool true) [.pass]] else []
    goOn (.ifElse c [.pass] [] :: stop) [claim]
  | .ifElse (.call "$at" [.int n, .call "$ctif" [c]]) a b => do
    let c ← r.expr static c
    let claim ← conditionClaim c
    let known := (norm (← get).table false (joinChains c)).truth?
    decide_ (some n.toNat) known
    if known.isSome && !(c matches .bool _) then addExtra (.discard c)
    let head : Expr := known.elim c .bool
    let a ← branch [claim] (fun rest => .ifElse head rest []) a
    let b ← if b.isEmpty then pure [] else branch [claim.otherwise] (fun rest => .ifElse head [.pass] rest) b
    if let some k := known then
      let st ← get
      let place := (st.reading.head?.map (·.place st.out)).getD ""
      set { st with unchosen := (place, if k then b else a) :: st.unchosen }
    goOn [.ifElse head a b]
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
error, after the value of a variable. Each name of `seen` tells whether it is a
constant. -/
def withRepeats (seen : List (Name × Bool)) : List Stmt → M (List Stmt)
  | [] => pure []
  | s :: ss => do
    let names : List (Name × Bool) := match s with
      | .decl x .. => match constName? x with
        | some c => (c.splitOn ", ").map (·, true)
        | none => [(x, false)]
      | .refDecl x _ => [(x, false)]
      | _ => []
    let own : List Stmt := match s with
      | .decl x _ (some e) => if (constName? x).isSome then [] else [.discard e]
      | .refDecl _ e => [.discard e]
      | _ => []
    let read ← match names.find? fun (x, c) => seen.any fun (y, d) => x == y && (c || d) with
      | some (x, _) => pure (own ++ [← errorStmt (.duplicate x)])
      | none => pure [s]
    pure (read ++ (← withRepeats (names ++ seen) ss))

/-- The names that the block of the scope `sc` has before its first statement,
none of them a constant: the parameters, those in brackets too, where the block
is the body of a function. -/
def blockNames (sc : Scope) : M (List (Name × Bool)) := do
  let own := (← get).own
  let names := if sc.wrap [.pass] matches [.pass] then sc.within.params.map (·.name) ++ own else []
  pure (names.map (·, false))

/-- A name that the struct `sd` of `source` declares twice, where one of the two
is a constant or one of its parameters in brackets `params`. -/
def repeatedMember (source : Program) (sd : StructDecl) (params : List Name) : Option Name :=
  let constants := source.constants.flatMap fun c => if c.owner == some sd.name then c.name.splitOn ", " else []
  let others := sd.fields.map (·.1) ++ sd.methods.map (·.name)
  params.find? (constants ++ others).contains <|>
    constants.find? fun x => others.contains x || constants.count x > 1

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
error stands where its statement does, and what follows a `return` is read
too. -/
def declaredBlock (r : Reader) : Scope → List Stmt → M (List Stmt)
  | _, [] => pure []
  | sc, s :: rest => do
    let before ← takeExtra
    let read ← caught (do
        match ← declaredStep r sc s with
        | some read => pure read
        | none => stmtStep r sc s)
      fun e => do
        let bound := match s with
          | .decl x .. | .refDecl x _ => [x]
          | _ => []
        pure { out := [← errorStmt e], scope := sc.dynamics bound }
    let extra ← takeExtra
    pure (before ++ extra ++ read.out ++ (← declaredBlock r read.scope rest))

end MojoGrimoire.Comptime
