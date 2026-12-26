import MojoGrimoire.Parse.MatchTree
import MojoGrimoire.Parse.PatternCoverage
import MojoGrimoire.Parse.MatchTake
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Shadows

/-!
The statements that take a pattern, `match`, `if case`, `while case` and
`guard`, as `if` statements and declarations (#1810).

The subject is evaluated once. A variable, or a field of one, is matched
where it is. Any other place is held by a reference, and a new value in a
hidden variable, which then belongs to the match, as `x` does when the
subject is `x^`. Then the cases are tried (`BodyScope.caseTree`), and the one
that matches binds its names, tests its `if` clause and runs its body.

A name is a reference to its part. Through a bare name the part cannot
change, and so through any name when the match owns the subject. `var a` is a
copy of the part, unless the case takes the value apart
(`BodyScope.takeApart`). Naming an element of a tuple, or what a case holds,
is a use of the subject even when the name is not used, and so is any `var`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A case as written: its pattern, the names that it binds, whether an `if`
clause follows and whether that is `True`, and what inference makes of its
statements, those that declare the names first, where the names stand for
known parts. -/
structure MatchCase where
  pattern : Expr
  names : List (BindingKind × Name)
  guarded : Option Bool
  code : TyEnv → List Stmt

/-- A subject: its place, its type, and whether the match owns it. `value` is
the expression when it is a new value. -/
structure Subject where
  place : Place
  ty : Ty
  owned : Bool
  value : Option Expr := none

/-- Whether a match looks at the place `p` where it is: a variable, or a field
of one. -/
def matchedInPlace : Place → Bool
  | .var _ => true
  | .field p _ => matchedInPlace p
  | _ => false

/-- Evaluates the subject `e`. -/
def BodyScope.subject (sc : BodyScope) (e : Expr) : LowerM Subject := do
  let e ← sc.lower .unknown (bindExpr sc.prog (← get).env e)
  let env := (← get).env
  let (e', t) := inferExpr sc.prog env .unknown e
  let t := (materialized e' t).getD .unknown
  let h : Name := "$match" ++ toString env.mark
  match e, e' with
  | .place (.transferred (.var x)), _ =>
    -- A hidden variable holds the value of a conditional expression.
    if x.startsWith condMark then return ⟨.var x, t, true, none⟩
    sc.emit (.refDecl h e)
    pure ⟨.var h, t, false, none⟩
  | .place p, .place _ =>
    if matchedInPlace p then return ⟨p, t, false, none⟩
    sc.emit (.refDecl h e)
    pure ⟨.var h, t, false, none⟩
  | .transfer p, _ =>
    -- A field does not move: the match takes it where it is.
    if p matches .field .. && matchedInPlace p then return ⟨p, t, true, none⟩
    sc.emit (.discard e)
    pure ⟨p, t, e' matches .transfer _, none⟩
  | _, _ =>
    if env.refResult sc.prog e' then
      sc.emit (.refDecl h e)
      pure ⟨.var h, t, false, none⟩
    else
      sc.emit (.decl h .unknown (some e))
      pure ⟨.var h, t, true, some e⟩

/-- Whether the subject is a literal: a number that a variable holds is a
sequence, and a literal is none. -/
def Subject.isLiteral (s : Subject) : Bool := s.value.any Parse.isLiteral

/-- Whether the pattern looks at the elements of the value that it is for. -/
def asksElements : Expr → Bool
  | .call "$elements" _ => true
  | .call "$or" [p, q] => asksElements p || asksElements q
  | .call "$as" [p, _] => asksElements p
  | _ => false

/-- How the name of the part `p` of the subject `s` gets its value, when the
case does not take the subject apart. -/
def Subject.way (s : Subject) (p : Part) : BindingWay :=
  match p.kind with
  | .plain => .refers true
  | .ref => .refers (s.owned && !p.made)
  | .var => .copies

/-- The part `p` of the subject `s`, when the case does not take the subject
apart. -/
def Subject.bound (s : Subject) (p : Part) : Part :=
  { p with way := s.way p, owned := s.owned }

/-- The names `var x` of the case `c` whose parts are new values that it read,
with the hidden variables that hold them: such a name is the variable itself,
but where an `if` clause looks at the names first, it takes the value from it. -/
def MatchCase.reading (c : MatchCase) (parts : List Part) : List (Nat × Name × Name × Ty) :=
  if c.guarded.isSome then [] else parts.filterMap fun p => match p.place, p.kind, p.made with
    | .var h, .var, true => (c.names[p.index]?).map fun (_, x) => (p.index, x, h, p.ty)
    | _, _, _ => none

/-- The variable that stands for `x`, when the pattern `e` is `var x` for the
whole subject `s`, which is one. -/
def Subject.renamed? (s : Subject) (e : Expr) (names : List (BindingKind × Name)) : Option (Name × Name) := do
  let (.var, i) ← patternName? e | none
  let .var y := s.place | none
  pure ((← names[i]?).2, y)

/-- The place `q` with `p` in place of the variable `x` that it starts with. -/
def startedAt (x : Name) (p : Place) : Place → Place
  | .var y => if x == y then p else .var y
  | .field q f => .field (startedAt x p q) f
  | q => q

/-- The statements `block`, where the name `x` stands for the place `p`: a value
that moves out of `x` moves out of `p`. Any other use is one of a reference. -/
def movingFrom (x : Name) (p : Place) (block : List Stmt) : List Stmt :=
  Stmt.blockMapIn id (fun
    | .transfer q => .transfer (startedAt x p q)
    | e => e) block

/-- The statements of the case `c`, once its tests hold, where its names
stand for the first of `choices` whose hidden variables have their values.
`owned` holds when it may take the subject `s` apart. -/
def BodyScope.runCase (sc : BodyScope) (base : Name) (s : Subject) (c : MatchCase) :
    List PartChoice → LowerM (List Stmt)
  | [] => return c.code (← get).env
  | n :: rest => do
    let vars := c.names.any (·.1 == .var)
    let takes := s.owned && c.guarded.isNone && vars && takesApart sc.prog 64 s.ty c.pattern
    let env := (← get).env
    if takes then
      if let some (x, y) := s.renamed? c.pattern c.names then
        let env := { env.push x s.ty with parts := n.parts.map ({ · with way := .taken }) }
        return (Stmt.blockUnshadow [[(x, y)]] 0 shadowName (c.code env)).1
      if s.place matches .field .. && (patternName? c.pattern).isSome then
        let block := c.code { env with parts := n.parts.map ({ · with way := .refers false, owned := true }) }
        return c.names.foldl (fun block (_, x) => movingFrom x s.place block) block
      return ← asBlock do
        sc.takeWhole (fun i => ((c.names[i]?).map (·.2)).getD "_") s.place s.ty c.pattern
        let env := { (← get).env with parts := n.parts.map ({ · with way := .taken }) }
        modify fun st => { st with done := (c.code env).reverse ++ st.done }
    let held := c.reading n.parts
    let parts := n.parts.map fun p => if held.any (·.1 == p.index) then { p with way := .taken } else s.bound p
    let env := held.foldl (fun env (_, x, _, t) => env.push x t) env
    let block := (Stmt.blockUnshadow [held.map fun (_, x, h, _) => (x, h)] 0 shadowName (c.code { env with parts })).1
    if rest.isEmpty then return block
    let chosen (n : Nat × Bool) : Expr :=
      let h : Expr := .place (.var (choiceName base n.1))
      if n.2 then h else .unary .not h
    let test := match n.chosen.map chosen with
      | [] => .bool true
      | e :: es => es.foldl (.binary .and) e
    pure [.ifElse (inferCond sc.prog env test) block (← sc.runCase base s c rest)]

/-- The subject as an expression, when it is a new value of a type that is used
by value and the case `m` has a `ref` for the whole: no reference to such a
value can be bound. -/
def Subject.unreferable? (prog : Program) (s : Subject) (m : PatternMeaning) : Option Expr := do
  let e ← s.value
  guard (byValueIn prog s.ty && m.names.any (·.parts.any fun p => p.kind == .ref && p.place == s.place))
  pure e

/-- Declares again a name that the pattern has twice among its `names`, which
the checker rejects, used or not. -/
def rejectTwice (names : List (BindingKind × Name)) : LowerM Unit := do
  let xs := (names.map (·.2)).filter (· != "_")
  let again := xs.zipIdx.find? fun (x, i) => (xs.take i).contains x
  if let some (x, _) := again then
    let decl : Stmt := .decl x .int (some (.int 0))
    addInferred (neverRun [decl, decl])

/-- The numbers of the hidden variables that remember which alternative of the
patterns `ms` matched. -/
def choicesOf (ms : List PatternMeaning) : List Nat :=
  (ms.flatMap fun m => m.names.flatMap (·.chosen.map (·.1))).eraseDups

/-- What rejects a match of the subject `e` by the `patterns`, when it is the
name of a type, which is no value: the first pattern that asks for one. A literal is
compared with the type, a name cannot stand for it, and no `ref` can refer to it. -/
def typeSubject? (prog : Program) (env : TyEnv) (e : Expr) (patterns : List Expr) : Option Stmt := do
  let t ← (inferExpr prog env .unknown (bindExpr prog env e)).2.filter isTypeValueTy
  let h : Name := "$match" ++ toString env.mark
  let rec compared : List PatternTest → Option Stmt
    | .holds _ _ (.binary .eq (.place _) x) :: _ => some (.discard (.binary .eq e x))
    | .either _ ps _ :: _ => compared ps
    | _ => none
  patterns.findSome? fun p =>
    match (patternMeaning prog env (.var h) t .whole p).run true |>.run 0 with
    | .error fault => some (.expr (.call fault.callee []))
    | .ok (m, _) => (compared m.tests).orElse fun _ =>
      ((m.names.flatMap (·.parts)).head?).map fun
        | { kind := .ref, .. } => .expr (.call CaseFault.unreferable.callee [])
        | _ => .decl h .unknown (some e)

/-- The statements that a match of the subject `e` by the `cases` is, with
what runs when none of them matches, `other`. When `whole` holds, the cases
may cover the type of the subject together, else only one that matches
everything does. A case that never runs is still checked. -/
def BodyScope.matched (sc : BodyScope) (whole : Bool) (e : Expr) (cases : List MatchCase)
    (other : TyEnv → List Stmt) : LowerM Unit := do
  if let some wrong := typeSubject? sc.prog (← get).env e (cases.map (·.pattern)) then return ← sc.emit wrong
  let s ← sc.subject e
  if s.ty == .unknown then return ← sc.emit (.discard e)
  let env := (← get).env
  let base : Name := "$match" ++ toString env.mark
  if s.isLiteral && cases.any (asksElements ·.pattern) then
    return ← sc.emit (.expr (.call (CaseFault.pattern "a list pattern for a literal").callee []))
  let meanings := (cases.mapM fun c => patternMeaning sc.prog env s.place s.ty .whole c.pattern).run true |>.run 0
  match meanings with
  | .error fault => sc.emit (.expr (.call fault.callee []))
  | .ok (ms, _) =>
    for n in choicesOf ms do sc.emit (.decl (choiceName base n) .bool (some (.bool false)))
    let before (k : Nat) : List Matched := ((cases.zip ms).take k).filterMap fun (c, m) =>
      if c.guarded.isNone || c.guarded == some true && !m.matched.refutable then some m.matched else none
    for c in cases do rejectTwice c.names
    if let some e := ms.findSome? (s.unreferable? sc.prog) then sc.emit (.refDecl "$ref" e)
    let certain (k : Nat) : Bool :=
      if (before k).any (fun m => match m with | .literal e => s.value == some e | _ => false) then true else
      if whole then covered sc.prog s.ty (before k) else (before k).any (!·.refutable)
    let n := (List.range (cases.length + 1)).find? certain
    let rows := (cases.zip ms).mapIdx fun i (c, m) =>
      CaseRow.mk i m.tests (sc.runCase base s c m.names) c.guarded.isSome
    -- The numbers that a number is compared with are asked together, also after the one that it is.
    if s.isLiteral && !(s.value matches some (.str _)) then
      let asked := (rows.takeWhile (·.shared?.isSome)).flatMap (·.tests)
      if !asked.isEmpty then sc.checkTests base (asked.map (·.literally s.place s.value))
    let repeated (r : CaseRow) : Bool := (ms[r.number]?).any fun m => repeatsLiterals (before r.number) m.matched
    let live := (rows.take (n.getD rows.length)).filter fun r =>
      !((ms[r.number]?).any fun m => neverMatches sc.prog s.ty (before r.number) m.matched)
    let live := live.map fun r => if repeated r then { r with run := pure [nextCase] } else r
    let fuel := live.foldl (fun k r => k + r.tests.length + 1) 1
    let (tree, ran) ← sc.caseTree base (if s.isLiteral then some (·.literally s.place s.value) else none) n.isSome fuel live
    let dead ← (rows.filter fun r => repeated r || !ran.contains r.number).flatMapM fun r => do
      let tests ← asBlock (sc.runTests base (((ms[r.number]?).elim [] (·.tests)).map (·.literally s.place s.value)))
      let block ← asBlock do
        sc.runReads base ((ms[r.number]?).elim [] (·.tests))
        let run ← r.run
        modify fun st => { st with done := run.reverse ++ st.done }
      pure [tried tests [], tried block []]
    addInferred (tried tree ((if dead.isEmpty then [] else [neverRun dead]) ++ other (← get).env))

/-- The parts of the only case of a `guard`, whose names the statements after
it see. -/
def BodyScope.guarded (sc : BodyScope) (p e : Expr) (names : List (BindingKind × Name))
    (other : TyEnv → List Stmt) : LowerM Unit := do
  let s ← sc.subject e
  if s.ty == .unknown then return ← sc.emit (.discard e)
  let env := (← get).env
  let base : Name := "$match" ++ toString env.mark
  match (patternMeaning sc.prog env s.place s.ty .whole p).run true |>.run 0 with
  | .error fault => sc.emit (.expr (.call fault.callee []))
  | .ok (m, _) =>
    for n in choicesOf [m] do sc.emit (.decl (choiceName base n) .bool (some (.bool false)))
    rejectTwice names
    let row := CaseRow.mk 0 m.tests (pure []) false
    let (tree, _) ← sc.caseTree base none (!m.matched.refutable) (m.tests.length + 2) [row]
    addInferred (tried tree (other (← get).env))
    sc.runReads base m.tests
    let parts := (m.names.head?.getD {}).parts
    let takes := s.owned && names.any (·.1 == .var) && takesApart sc.prog 64 s.ty p
    if takes then sc.takeWhole (fun i => ((names[i]?).map (·.2)).getD "_") s.place s.ty p
    let bound (p : Part) : Part := if takes then { p with way := .taken } else s.bound p
    modify fun st => { st with env := { st.env with parts := parts.map bound } }

/-- Gives the name `x` of the part `p` the new value `e`: `var x` is a variable
of its own, and `x` alone one that does not change, but for a view. No `ref x` can be bound to
it. A name that is not `used` still takes the value. -/
def BodyScope.bindNew (sc : BodyScope) (x : Name) (p : Part) (e : Expr) (used : Bool) : LowerM Unit := do
  if p.kind == .ref then addInferred (.expr (.call CaseFault.unreferable.callee []))
  else if !used then sc.emit (.discard e)
  else if p.kind == .var then sc.emit (.decl x .unknown (some e))
  else match (inferExpr sc.prog (← get).env .unknown e).2 with
    | none | some .unknown => sc.emit (.decl x .unknown (some e))
    | some (.listIter _ (.view _)) =>
      sc.emit (.decl x .unknown (some e))
      modify fun st => { st with env := { st.env with loopViews := x :: st.env.loopViews } }
    | some t =>
      let h : Name := "$part" ++ toString (← get).env.mark
      sc.emit (.decl h .unknown (some e))
      sc.emit (.refDecl x (fixedPlace t (.place (.var h))))

/-- The value of the elements `r` of the sequence of the part `p`. A view of a
subject that the match owns only reads it. -/
def BodyScope.restValue (sc : BodyScope) (p : Part) (r : Rest) : LowerM Expr := do
  if !p.owned then return r.value p.ty p.place
  let h : Name := "$whole" ++ toString (← get).env.mark
  sc.emit (.refDecl h (fixedPlace p.ty (.place p.place)))
  return r.value p.ty (.var h)

/-- The statements that the statement `s` at the start of a case stands for,
before the statements `rest`, if it declares a name of the pattern or is the
`if` clause. -/
def BodyScope.caseStmt (sc : BodyScope) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    Option (List Stmt × TyEnv) :=
  let run (m : LowerM Unit) : List Stmt × TyEnv :=
    let ((), st) := m.run { env }
    (st.done.reverse, st.env)
  match s with
  | .expr (.call "$when" [c]) => some <| run do
    addInferred (.ifElse (← sc.condition c) [] [nextCase])
  | .decl x _ (some (.call f [.int (.ofNat i)])) | .refDecl x (.call f [.int (.ofNat i)]) => do
    guard (BindingKind.all.any (·.part == f))
    let p ← env.parts.find? (·.index == i)
    let used := Stmt.blockNames x rest
    some <| run do
      let place : Expr := .place p.place
      if let some r := p.rest then return ← sc.bindNew x p (← sc.restValue p r) used
      if p.element && env.makesNew sc.prog (inferExpr sc.prog env .unknown place).1 then return ← sc.bindNew x p place used
      match p.way with
      | .taken => pure ()
      | .copies =>
        if !used then sc.emit (.discard place)
        sc.emit (.decl x .unknown (some place))
      | .refers fixed =>
        if !used then (if p.element then sc.emit (.discard place) else pure ()) else
        if !fixed then
          sc.emit (.refDecl x place)
          -- A `var` names what the match took, so its value may move on.
          if p.owned && p.kind == .var then modify fun st => { st with env := { st.env with localRefs := st.env.localRefs.filter (· != x) } }
        else sc.emit (.refDecl x (fixedPlace p.ty place))
  | _ => none

/-- The cases that the statements of a `match` hold, where `codes` is what
inference makes of the block of each. -/
def casesIn (cases : List Stmt) (codes : List (TyEnv → List Stmt)) : List MatchCase :=
  (cases.zip codes).filterMap fun
    | (.ifElse (.call "$of" [p]) b _, code) =>
      let (names, rest) := binders b
      let test := (caseCondition rest).1
      some ⟨p, names, test.map (· matches .bool true), code⟩
    | _ => none

/-- The callee that marks the end of the block of a `guard`, which no way may
reach. -/
def guardEnd : Stmt := .discard (.call fallsCall [])

/-- The statements that the `if` of the condition `c` with the blocks `a` and
`b` is, before the statements `rest`, if it stands for a statement that takes
a pattern or for a `guard`, with the types in scope after it. `yes` and `no`
are what inference makes of the two blocks, and `cases` of the blocks of the
cases in the first. -/
def BodyScope.matchStmt (sc : BodyScope) (env : TyEnv) (c : Expr) (a rest : List Stmt)
    (yes no : TyEnv → List Stmt) (cases : List (TyEnv → List Stmt)) : Option (List Stmt × TyEnv) :=
  let run (m : LowerM Unit) : List Stmt × TyEnv :=
    let ((), st) := m.run { env }
    (st.done.reverse, st.env)
  let leaving (env : TyEnv) : List Stmt := no env ++ [guardEnd]
  match c with
  | .call "$match" [e] => some <| run <| sc.matched true e (casesIn a cases) no
  | .call "$ifcase" [p, e] => some <| run <| sc.matched false e [⟨p, (binders a).1, none, yes⟩] no
  | .call "$guard" [c] => some <| run do
    addInferred (.ifElse (← sc.condition c) [] (leaving (← get).env))
  | .call "$guardcase" [p, e] => some <| run <| sc.guarded p e (binders rest).1 leaving
  | _ => none

/-- The statements that a loop with the condition `c` runs in each round, if
that is `case p = e`: they leave the loop when `p` does not match. -/
def BodyScope.matchLoop (sc : BodyScope) (env : TyEnv) (c : Expr) (body : List Stmt)
    (code : TyEnv → List Stmt) : Option Stmt :=
  match c with
  | .call "$ifcase" [p, e] =>
    let ((), st) := (sc.matched false e [⟨p, (binders body).1, none, code⟩]
      fun _ => [.loopExit .breakLoop]).run { env }
    some (.whileLoop (.bool true) st.done.reverse)
  | _ => none

end MojoGrimoire.Parse
