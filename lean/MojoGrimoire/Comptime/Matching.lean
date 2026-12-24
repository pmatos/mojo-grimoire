import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Pattern
import MojoGrimoire.Core.Comptime
import MojoGrimoire.Parse.TargetNames
import MojoGrimoire.Parse.PatternTests

/-!
The patterns of compile-time code as conditions of `comptime if` (#1810).

A `comptime match` is a chain of `comptime if` and `elif`. A pattern asks
with `==` whether the subject, or a part of it when it is a tuple, equals a
value. A name in it is a constant for that part. No case has to match, and
each block is checked whether or not it is chosen, as in any `comptime if`
(`tests/sweep/match-patterns/README.md`). In the same way `comptime if case`
and `comptime guard case` ask one such question, and the block of a
`comptime guard` runs when its condition is false.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Parse

/-- Why a pattern of compile-time code stands for no condition: a fault that
the program is rejected for, or a construct outside the subset. -/
inductive PatternStop where
  | fault (what : CaseFault)
  | outside (what : String)

/-- The callee of a statement that stands for a construct outside the subset. -/
def outsideCall : Name := "$outside"

/-- The statement that stands for a pattern that has no condition. -/
def PatternStop.stmt : PatternStop → Stmt
  | .fault what => .expr (.call what.callee [])
  | .outside what => .expr (.call outsideCall [.str what])

/-- What a pattern asks of a constant, or one of the alternatives of a pattern:
each question is a condition of its own. `names` holds the constant that each
of its names stands for, by the name's number. -/
structure Asked where
  conditions : List Expr := []
  names : List (Nat × Expr) := []

/-- What both of the patterns that ask `a` and `b` ask. -/
def Asked.and (a b : Asked) : Asked := ⟨a.conditions ++ b.conditions, a.names ++ b.names⟩

/-- The conditions `cs` as one, if there are any. -/
def allOf? : List Expr → Option Expr
  | [] => none
  | c :: cs => some (cs.foldl (.binary .and) c)

/-- The alternatives of two patterns that both match. -/
def bothAsked (xs ys : List Asked) : List Asked := xs.flatMap fun x => ys.map x.and

/-- The alternatives `xs` as one question, if none has a name. -/
def mergedAsked (xs : List Asked) : List Asked :=
  if xs.any (!·.names.isEmpty) then xs else
  match xs.mapM fun x => allOf? x.conditions with
  | none => [{}]
  | some [] => []
  | some (c :: cs) => [{ conditions := [cs.foldl (.binary .or) c] }]

/-- The `i`th part of the constant `e`, which has a name. -/
def constantPart (e : Expr) (i : Nat) : Expr :=
  match e with
  | .place p => .place (.index p (.int i))
  | e => e

mutual
/-- What the pattern asks of the constant `e`, by its alternatives. Those
without names are one. -/
def askedOf (e : Expr) : Expr → Except PatternStop (List Asked)
  | .call "$any" [] => pure [{}]
  | .call "$equals" [v] | .call "$member" [v] => pure [{ conditions := [.binary .eq e v] }]
  | .call "$value" _ => throw (.fault (.pattern "an expression that is no pattern"))
  | .call "$case" [.list .unknown [], .str c] =>
    pure [{ conditions := [.binary .eq e (.call (caseOfExpected false) [.str c])] }]
  | .call "$tuple" ps => askedOfParts e 0 ps
  | .call "$or" [p, q] => do pure (mergedAsked ((← askedOf e p) ++ (← askedOf e q)))
  | .call "$as" [p, q] => do pure (bothAsked (← askedOf e p) (← askedOf e q))
  | .call f [.int (.ofNat i)] =>
    match patternName? (.call f [.int i]) with
    | some (.plain, i) => pure [{ names := [(i, e)] }]
    | some _ => throw (.fault (.pattern "a constant that a pattern binds with a word"))
    | none => throw (.outside "a pattern for what a compile-time value holds")
  | .call _ _ => throw (.outside "a pattern for what a compile-time value holds")
  | v => pure [{ conditions := [.binary .eq e v] }]

/-- What the patterns after the first `i` of a tuple pattern ask of the parts of
the constant `e`. -/
def askedOfParts (e : Expr) (i : Nat) : List Expr → Except PatternStop (List Asked)
  | [] => pure [{}]
  | p :: ps => do
    let first ← askedOf (constantPart e i) p
    pure (bothAsked first (← askedOfParts e (i + 1) ps))
end

/-- The callee of a statement that is rejected unless its first argument is a
tuple of as many parts as the second says. -/
def partsCall : Name := "$parts"

mutual
/-- The statements that check that each part of the constant `e` that the
pattern takes for a tuple is one of the length of the pattern. -/
def tupleChecks (e : Expr) : Expr → List Stmt
  | .call "$tuple" ps =>
    .expr (.call partsCall [e, .int ps.length]) :: tupleChecksIn e 0 ps
  | .call "$or" [p, q] => tupleChecks e p ++ tupleChecks e q
  | .call "$as" [p, _] => tupleChecks e p
  | _ => []

/-- `tupleChecks` for the patterns after the first `i` of a tuple pattern. -/
def tupleChecksIn (e : Expr) (i : Nat) : List Expr → List Stmt
  | [] => []
  | p :: ps => tupleChecks (constantPart e i) p ++ tupleChecksIn e (i + 1) ps
end

/-- The name of the constant that a pattern looks at. -/
def subjectName : Name := "$subject"

/-- The constants that the names of a pattern stand for, by the statements
`binders` that declare them. -/
def constantsOf (asked : Asked) (binders : List (BindingKind × Name)) : List (Name × Expr) :=
  binders.zipIdx.filterMap fun ((_, x), i) => (asked.names.lookup i).map (x, ·)

/-- The declarations of the constants `xs`. -/
def constantDecls (xs : List (Name × Expr)) : List Stmt :=
  xs.map fun (x, e) => .decl (constMark ++ x) .unknown (some e)

/-- The condition `c` with each of the constants `xs` in place of its name. -/
def withConstants (xs : List (Name × Expr)) (c : Expr) : Expr :=
  Id.run (Expr.visit (fun
    | .place (.var x) => xs.lookup x
    | _ => none) c)

/-- For each alternative of the pattern `p` for the constant `e` its condition,
if it has one, and the block `b` that sees the names of the pattern. The block
starts with their declarations, and with the condition that follows the
pattern of a case. -/
def patternBlocks (e p : Expr) (b : List Stmt) : Except PatternStop (List (Option Expr × List Stmt)) := do
  let alternatives ← askedOf e p
  let (names, b) := binders b
  let (own, b) := caseCondition b
  pure (alternatives.map fun asked =>
    let xs := constantsOf asked names
    (allOf? (asked.conditions ++ (own.map (withConstants xs)).toList), constantDecls xs ++ b))

/-- The `comptime if` that asks `c`. -/
def ctIf (c : Expr) (a b : List Stmt) : Stmt := .ifElse (.call ctIfCall [c]) a b

/-- The block that runs the first of `blocks` whose condition holds, and else
`rest`. -/
def firstHolding (blocks : List (Option Expr × List Stmt)) (rest : List Stmt) : List Stmt :=
  blocks.foldr (init := rest) fun (c, b) rest =>
    if c.isNone && rest.isEmpty then b else [ctIf (c.getD (.bool true)) b rest]

/-- Which constants the pattern matches, as far as coverage looks at it. The
type of the subject is not known here, so the pattern `.c` or `E.c` is one for
a case, and only the names of the cases tell of which type. -/
def coversOf : Expr → Matched
  | .call "$any" [] => .all
  | .bool b | .call "$equals" [.bool b] => .case (toString b)
  | .call "$case" [_, .str c] | .call "$member" [.place (.field (.var _) c)] => .case c
  | .call "$tuple" ps => .parts (partsOf ps)
  | .call "$or" [p, q] => .either (coversOf p) (coversOf q)
  | .call "$as" [p, _] => coversOf p
  | p => if (patternName? p).isSome then .all else .some
where
  /-- `coversOf` for each of the parts of a tuple. -/
  partsOf : List Expr → List Matched
    | [] => []
    | p :: ps => coversOf p :: partsOf ps

/-- The names of the cases that the values `m` have, if no part of a tuple is
one. -/
def casesIn : Matched → List Name
  | .case c => [c]
  | .either p q => casesIn p ++ casesIn q
  | _ => []

/-- The parts of each tuple among the values `m`. -/
def tuplesIn : Matched → List (List Matched)
  | .parts ps => [ps]
  | .either p q => tuplesIn p ++ tuplesIn q
  | _ => []

/-- The values, told apart by their cases, of the types that patterns for the
values `ms` can be for, in a program with the types with cases `types`: `Bool`,
each type that has the cases they name, or a tuple of such types. `fuel` bounds
how deep it nests. -/
def constantValues? (types : List CaseType) : Nat → List Matched → Option (List CaseValue)
  | 0, _ => none
  | fuel + 1, ms =>
    let names := ms.flatMap casesIn
    let tuples := ms.flatMap tuplesIn
    if names.any fun c => c == "true" || c == "false" then some [.case "true", .case "false"]
    else if !names.isEmpty then
      let fitting := types.filter fun t => names.all (t.cases.map (·.1)).contains
      if fitting.isEmpty then none else some (fitting.flatMap fun t => t.cases.map (.case ·.1))
    else do
      let first ← tuples.head?
      let parts ← (List.range first.length).mapM fun i => constantValues? types fuel (tuples.filterMap (·[i]?))
      guard (parts.foldl (· * ·.length) 1 ≤ coverageLimit)
      pure ((parts.foldr (fun vs rest => vs.flatMap fun v => rest.map (v :: ·)) [[]]).map .parts)

/-- Whether patterns that match the values `ms` cover every value of their
subject. -/
def constantsCovered (types : List CaseType) (ms : List Matched) : Bool :=
  ms.any (!·.refutable) || (constantValues? types 32 ms).any fun vs => vs.all fun v => ms.any (·.covers v)

/-- The cases of a `comptime match` of the constant `e` as a chain of
`comptime if`. The case with which they cover every value is its `else`, where
none follows. `seen` holds which values the cases before match, without those
that have a condition of their own. -/
def caseChain (types : List CaseType) (e : Expr) (seen : List Matched) : List Stmt → List Stmt
  | [] => []
  | .ifElse (.call "$of" [p]) body _ :: rest =>
    match patternBlocks e p body with
    | .error stop => [stop.stmt]
    | .ok blocks =>
      let own := (caseCondition (binders body).2).1
      let counts := own.all (· matches .bool true)
      let seen := if counts then seen ++ [coversOf p] else seen
      let last := blocks.getLast?.filter fun _ => counts && constantsCovered types seen
      firstHolding (match last with
        | some (_, b) => blocks.dropLast ++ [(none, b)]
        | none => blocks) (caseChain types e seen rest)
  | s :: _ => [s]

/-- The block `b` of a `comptime guard`, which runs when `c` is false and
goes nowhere at its end. -/
def ctGuard (c : Expr) (b : List Stmt) : Stmt := ctIf (.unary .not c) (b ++ [.discard (.call fallsCall [])]) []

/-- The constant that the patterns `ps` look at in the place of the subject `e`,
and the statements before them: the declaration of a constant for the subject,
if they look at its parts and it has no name, or if they ask nothing of it, and
the checks of its parts. -/
def subjectOf (e : Expr) (ps : List Expr) : Expr × List Stmt :=
  let place : Expr := .place (.var subjectName)
  let parts := ps.any fun p => !(tupleChecks place p).isEmpty
  let (e, new) := if parts && !(e matches .place _) || (ps.all fun p => !(coversOf p).refutable) then
    (place, [.decl (constMark ++ subjectName) .unknown (some e)]) else (e, [])
  (e, new ++ ps.flatMap (tupleChecks e))

/-- The statements `b`, which stand for one, as one. -/
def asOne : List Stmt → Stmt
  | [s] => s
  | b => ctIf (.bool true) b []

/-- The statement that asks the patterns `ps` for the subject `e`, where `chain`
gives its parts for the constant that they look at. -/
def withSubject (e : Expr) (ps : List Expr) (chain : Expr → List Stmt) : Stmt :=
  let (e, before) := subjectOf e ps
  asOne (before ++ chain e)

mutual
/-- The statement `s` with the patterns of its compile-time code as
conditions, in a program with the types with cases `types`, but for a
`comptime guard`, whose names the statements after it see (`withoutPatterns`). -/
def withoutPattern (types : List CaseType) : Stmt → Stmt
  | .ifElse c a b =>
    let (a, b) := (withoutPatterns types a, withoutPatterns types b)
    match c with
    | .call "$ctmatch" [e] =>
      let ps := a.filterMap fun | .ifElse (.call "$of" [p]) _ _ => some p | _ => none
      withSubject e ps fun e => caseChain types e [] a
    | .call "$ctif" [.call "$ifcase" [p, e]] =>
      withSubject e [p] fun e => match patternBlocks e p a with
        | .ok blocks => firstHolding blocks b
        | .error stop => [stop.stmt]
    | c => .ifElse c a b
  | .whileLoop c body => .whileLoop c (withoutPatterns types body)
  | s => s

/-- The statements with the patterns of their compile-time code as
conditions. The names of a `comptime guard case` are constants from there on. -/
def withoutPatterns (types : List CaseType) : List Stmt → List Stmt
  | [] => []
  | s :: ss =>
    let (s, rest) := (withoutPattern types s, withoutPatterns types ss)
    match s with
    | .ifElse (.call "$ctif" [.call "$guard" [c]]) _ b => ctGuard c b :: rest
    | .ifElse (.call "$ctif" [.call "$guardcase" [p, e]]) _ b =>
      let (e, before) := subjectOf e [p]
      before ++ match patternBlocks e p rest with
      | .ok [(c, rest)] => ctGuard (c.getD (.bool true)) b :: rest
      | .ok _ => (PatternStop.outside "a `comptime guard` with a name in one of several patterns").stmt :: rest
      | .error stop => stop.stmt :: rest
    | s => s :: rest
end

end MojoGrimoire.Comptime
