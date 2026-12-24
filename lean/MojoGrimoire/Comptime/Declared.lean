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

/-- The claims that hold in the types of a signature: `facts`, and those of its
own `where` in `sig`, the signature of the declaration `key` (`names` are in scope). One with an
error tells nothing here, since the check of the declaration reports it. -/
def signatureFacts (r : Reader) (key : Name) (names : List (Name × Meaning)) (sig : CtSig)
    (facts : List Claim := []) : M (List Claim) := do
  if sig.claims.isEmpty then return facts
  let sc : Scope := { names, within := declScope key, static := true, facts }
  let extra := (← get).extra
  let claims ← sig.claims.mapM fun c =>
    caught (do pure [← conditionClaim (← r.expr sc c)]) fun _ => pure []
  modify fun st => { st with extra }
  pure (← withFacts sc claims.flatten).facts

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
      let ms ← if ← inOtherFile then pure ms else ms.mapM fun (x, m) => do
        let m ← caught (force r sc m) fun e => do
          let mark ← marked e
          addExtra (.expr (.call mark []))
          pure (.value (.call mark []) t)
        pure (x, m)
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
