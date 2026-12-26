import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Pattern
import MojoGrimoire.Core.Comptime
import MojoGrimoire.Parse.TargetNames
import MojoGrimoire.Parse.PatternTests

/-!
The patterns of compile-time code as conditions of `comptime if` (#1810).

A `comptime match` is a chain of `comptime if` and `elif`. A pattern asks
with `==` whether the subject, or a part of it when it is a tuple, equals a
value. A name in it is a constant for that part. What a pattern asks of the
payload of a case, of a struct or of a sequence is a question of its own
(`asksCall`), which the `match` of the running program answers
(`MojoGrimoire.Comptime.PatternValues`). No case has to match, and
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
def outsideCall : Name := "$beyond"

/-- The statement that stands for a pattern that has no condition. -/
def PatternStop.stmt : PatternStop → Stmt
  | .fault what => .expr (.call what.callee [])
  | .outside what => .expr (.call outsideCall [.str what])

/-- The callee of the question whether the constant that is its first argument
matches the pattern that is its second. -/
def asksCall : Name := "$asks"

/-- The callee of the part of a constant, its first argument, that the name with
the number that is the third argument stands for in the pattern that is the
second. -/
def namedCall : Name := "$named"

/-- The callee of a statement that is rejected unless the pattern that is its
second argument is one for the constant that is the first. -/
def fitsCall : Name := "$fits"

mutual
/-- The numbers of the names that the pattern `p` binds, with their kinds. -/
def patternNames (p : Expr) : List (BindingKind × Nat) :=
  match p with
  | .call f [.int (.ofNat i)] => (patternName? (.call f [.int i])).toList
  | .call f ps => if f == "$equals" || f == "$member" || f == "$value" then [] else patternNamesIn ps
  | _ => []

/-- `patternNames` of each of the patterns `ps`. -/
def patternNamesIn : List Expr → List (BindingKind × Nat)
  | [] => []
  | p :: ps => patternNames p ++ patternNamesIn ps
end

mutual
/-- The patterns without a choice between names that the pattern `p` is, in the
order in which they are tried. -/
def alternativesOf : Expr → List Expr
  | .call "$or" [p, q] =>
    if (patternNames p).isEmpty then [.call "$or" [p, q]] else alternativesOf p ++ alternativesOf q
  | .call f ps => (alternativesIn ps).map (.call f)
  | p => [p]

/-- `alternativesOf` for patterns that all match. -/
def alternativesIn : List Expr → List (List Expr)
  | [] => [[]]
  | p :: ps => (alternativesOf p).flatMap fun q => (alternativesIn ps).map (q :: ·)
end

mutual
/-- Whether the pattern gives a name with `as` to something. -/
def namesPart : Expr → Bool
  | .call "$as" [_, q] => (patternName? q).isSome
  | .call _ ps => namesParts ps
  | _ => false

/-- Whether one of the patterns gives a name with `as` to something. -/
def namesParts : List Expr → Bool
  | [] => false
  | p :: ps => namesPart p || namesParts ps
end

/-- What a pattern asks of a constant, or one of the alternatives of a pattern:
each question is a condition of its own. `names` holds the constant that each
of its names stands for, by the name's number. -/
structure Asked where
  conditions : List Expr := []
  names : List (Nat × Expr) := []

/-- What the pattern `p` for the payload of a case, a struct or a sequence asks of
the constant `e`, by its alternatives. No name after `as` may stand for a part. -/
def askedInside (e p : Expr) : Except PatternStop (List Asked) := do
  if (patternNames p).any (·.1 != .plain) || namesPart p then
    throw (.fault (.pattern "a constant that a pattern binds with a word"))
  pure <| (alternativesOf p).map fun q =>
    ⟨[.call asksCall [e, q]], (patternNames q).map fun (_, i) => (i, .call namedCall [e, q, .int i])⟩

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

/-- Whether the pattern looks at more of the constant than whether it equals a
value, so that a type may not fit it. -/
def looksInside : Expr → Bool
  | .call "$or" [p, q] => looksInside p || looksInside q || !(patternNames p).isEmpty
  | .call "$as" [p, _] => looksInside p
  | .call "$member" [.place (.field (.var x) _)] => x == "Optional" || x == "Bool"
  | .call f _ => ["$tuple", "$case", "$case()", "$struct", "$elements"].contains f
  | _ => false

mutual
/-- What the pattern asks of the constant `e`, by its alternatives. Those
without names are one. -/
def askedOf (e : Expr) : Expr → Except PatternStop (List Asked)
  | .call "$any" [] => pure [{}]
  | .call "$member" [.place (.field (.var "Optional") c)] =>
    askedInside e (.call "$member" [.place (.field (.var "Optional") c)])
  | .call "$equals" [v] | .call "$member" [v] => pure [{ conditions := [.binary .eq e v] }]
  | .call "$value" _ => throw (.fault (.pattern "an expression that is no pattern"))
  | .call "$case" [.list .unknown [], .str c] =>
    -- The cases of an `Optional` are no values.
    if c == "some" || c == "none" then askedInside e (.call "$case" [.list .unknown [], .str c]) else
    pure [{ conditions := [.binary .eq e (.call (caseOfExpected false) [.str c])] }]
  | .call "$tuple" ps =>
    if !ps.any looksInside then askedOfParts e 0 ps else do
      let asked ← askedInside e (.call "$tuple" ps)
      -- A part with a name is a constant of its own.
      let named := ps.zipIdx.filterMap fun (p, i) => (patternName? p).map fun (_, x) => (x, constantPart e i)
      pure (asked.map fun a => { a with names := a.names.map fun (x, v) => (x, (named.lookup x).getD v) })
  | .call "$or" [p, q] => do pure (mergedAsked ((← askedOf e p) ++ (← askedOf e q)))
  | .call "$as" [p, q] => do pure (bothAsked (← askedOf e p) (← askedOf e q))
  | .call "$case" ps => askedInside e (.call "$case" ps)
  | .call "$case()" ps => askedInside e (.call "$case()" ps)
  | .call "$struct" ps => askedInside e (.call "$struct" ps)
  | .call "$elements" ps => askedInside e (.call "$elements" ps)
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
    if namesPart p then throw (.fault (.pattern "a name with `as` for a part of a constant"))
    let first ← askedOf (constantPart e i) p
    pure (bothAsked first (← askedOfParts e (i + 1) ps))
end

/-- The statement that checks that the pattern `p` is one for the constant
`e`, if it may not be. -/
def fitCheck (e p : Expr) : List Stmt := if looksInside p then [.expr (.call fitsCall [e, p])] else []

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

/-- Whether one of the alternatives `asked` holds. -/
def anyAsked (asked : List Asked) : Expr :=
  match asked.map fun x => (allOf? x.conditions).getD (.bool true) with
  | [] => .bool true
  | c :: cs => cs.foldl (.binary .or) c

/-- The constants of the first alternative of `asked` that holds, where one of
them does. -/
def firstAsked : List Asked → Asked
  | [] => {}
  | [x] => x
  | x :: xs =>
    let rest := firstAsked xs
    { names := x.names.map fun (i, e) =>
        (i, .call condCall [(allOf? x.conditions).getD (.bool true), e, (rest.names.lookup i).getD e]) }

/-- The `comptime if` that asks `c`. -/
def ctIf (c : Expr) (a b : List Stmt) : Stmt := .ifElse (.call ctIfCall [c]) a b

/-- The block that runs the first of `blocks` whose condition holds, and else
`rest`. -/
def firstHolding (blocks : List (Option Expr × List Stmt)) (rest : List Stmt) : List Stmt :=
  blocks.foldr (init := rest) fun (c, b) rest =>
    if c.isNone && rest.isEmpty then b else [ctIf (c.getD (.bool true)) b rest]

/-- Whether the pattern matches every value, whatever its type is. -/
def matchesAll : Expr → Bool
  | .call "$any" [] => true
  | .call "$or" [p, q] => matchesAll p || matchesAll q
  | .call "$as" [p, _] => matchesAll p
  | p => (patternName? p).isSome

/-- The callee of the question whether the patterns after its first argument
together match every value of the type of that. -/
def coversCall : Name := "$covers"

/-- The block that no path leaves. -/
def noWay : List Stmt := [.whileLoop (.bool true) [.pass]]

/-- The cases of a `comptime match` of the constant `e` as a chain of
`comptime if`. Where the patterns cover every value, no path goes past the
last. `seen` holds the patterns of the cases before, without those that have a
condition of their own. -/
def caseChain (e : Expr) (seen : List Expr) : List Stmt → List Stmt
  | [] => if seen.isEmpty || seen.any matchesAll then [] else [ctIf (.call coversCall (e :: seen)) noWay []]
  | .ifElse (.call "$of" [p]) body _ :: rest =>
    match patternBlocks e p body with
    | .error stop => [stop.stmt]
    | .ok blocks =>
      let counts := (caseCondition (binders body).2).1.all (· matches .bool true)
      firstHolding blocks (caseChain e (if counts then seen ++ [p] else seen) rest)
  | s :: _ => [s]

/-- The block `b` of a `comptime guard`, which runs when `c` is false and
goes nowhere at its end. -/
def ctGuard (c : Expr) (b : List Stmt) : Stmt := ctIf (.unary .not c) (b ++ [.discard (.call fallsCall [])]) []

mutual
/-- Whether the pattern asks nothing of a value: it matches all, or is a tuple of
patterns that do. -/
def asksNothing : Expr → Bool
  | .call "$tuple" ps => allAskNothing ps
  | p => matchesAll p

/-- `asksNothing` for each of the patterns. -/
def allAskNothing : List Expr → Bool
  | [] => true
  | p :: ps => asksNothing p && allAskNothing ps
end

/-- The constant that the patterns `ps` look at in the place of the subject `e`,
and the statements before them: the declaration of a constant for the subject,
if they look at its parts and it has no name, or if they ask nothing of it, and
the checks of its parts. -/
def subjectOf (e : Expr) (ps : List Expr) : Expr × List Stmt :=
  let place : Expr := .place (.var subjectName)
  let parts := ps.any looksInside
  let (e, new) := if parts && !(e matches .place _) || ps.all asksNothing then
    (place, [.decl (constMark ++ subjectName) .unknown (some e)]) else (e, [])
  (e, new ++ ps.flatMap (fitCheck e))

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
conditions, but for a `comptime guard`, whose names the statements after it see (`withoutPatterns`). -/
def withoutPattern : Stmt → Stmt
  | .ifElse c a b =>
    let (a, b) := (withoutPatterns a, withoutPatterns b)
    match c with
    | .call "$ctmatch" [e] =>
      let ps := a.filterMap fun | .ifElse (.call "$of" [p]) _ _ => some p | _ => none
      withSubject e ps fun e => caseChain e [] a
    | .call "$ctif" [.call "$ifcase" [p, e]] =>
      withSubject e [p] fun e => match patternBlocks e p a with
        | .ok blocks => firstHolding blocks b
        | .error stop => [stop.stmt]
    | c => .ifElse c a b
  | .whileLoop c body => .whileLoop c (withoutPatterns body)
  | s => s

/-- The statements with the patterns of their compile-time code as
conditions. The names of a `comptime guard case` are constants from there on. -/
def withoutPatterns : List Stmt → List Stmt
  | [] => []
  | s :: ss =>
    let (s, rest) := (withoutPattern s, withoutPatterns ss)
    match s with
    | .ifElse (.call "$ctif" [.call "$guard" [c]]) _ b => ctGuard c b :: rest
    | .ifElse (.call "$ctif" [.call "$guardcase" [p, e]]) _ b =>
      let (e, before) := subjectOf e [p]
      before ++ match askedOf e p with
      | .ok asked =>
        let (names, rest) := binders rest
        ctGuard (anyAsked asked) b :: (constantDecls (constantsOf (firstAsked asked) names) ++ rest)
      | .error stop => stop.stmt :: rest
    | s => s :: rest
end

end MojoGrimoire.Comptime
