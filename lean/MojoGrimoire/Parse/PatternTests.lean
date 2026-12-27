import MojoGrimoire.Parse.PatternReads

/-!
What a pattern tests, and what its names stand for, once the type of the
subject is known (#1810).

A pattern is a list of tests, read from left to right. A test asks which case
a part of the subject has, or whether the part equals a value. Each part is a
place inside the subject: an element of a tuple or a list, a field of a
struct, or a value that a case holds. A name stands for such a part. An
alternative `p | q` is one test, which tries `p` and then `q`, and when it
binds names a hidden variable remembers which of the two matched.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether a value may fail to match. -/
def Matched.refutable : Matched → Bool
  | .all => false
  | .some | .within _ | .literal _ | .case _ => true
  | .parts ps => Matched.anyRefutable ps
  | .either p q => p.refutable && q.refutable

/-- Whether one of the parts `ps` may fail to match. -/
def Matched.anyRefutable : List Matched → Bool
  | [] => false
  | p :: ps => p.refutable || Matched.anyRefutable ps
end

/-- The meaning of a test of the place `p` by the condition `e`. -/
def testing (p : Place) (key : Option TestKey) (e : Expr) (matched : Matched) : PatternMeaning :=
  { tests := [.holds p key e], matched }

/-- The meaning of a pattern that tests the case `c`, by `test`, of the value
at `p`, and then what the case holds, by the patterns whose meaning is
`held`. -/
def testingCase (p : Place) (c : Name) (test : Expr) (held : PatternMeaning) : PatternMeaning :=
  { held with
    tests := .holds p (some (.case c)) test :: held.tests
    matched := if held.matched.refutable then .within c else .case c }

/-- Whether two alternatives bind the same names, each to parts of one type
and of one kind; else what is wrong. -/
def sameNames (ps qs : List PartChoice) : Except CaseFault Unit := do
  let (p, q) := ((ps.head?.getD {}).parts, (qs.head?.getD {}).parts)
  for (p, q) in [(p, q), (q, p)] do
    for x in p do
      let some y := q.find? (·.index == x.index) | throw (.pattern "alternatives that bind different names")
      if x.rest.isSome && x.kind != .var then throw (.pattern "alternatives that name the rest of a list")
      if x.kind != y.kind then throw (.pattern "alternatives that bind a name in different ways")
      if x.ty != y.ty then throw (.pattern "alternatives that bind a name to different types")

/-- What the struct pattern of the type `t` names is wrong for a value of the
type `u`, if it is. -/
def structMismatch (prog : Program) (t u : Ty) (args : List Expr) : Option CaseFault :=
  let given := args.filterMap fun | .call f _ => patternField? f | _ => none
  let named := match t with
    | .struct s => if (findStruct prog s).isSome then none else some s
    | _ => none
  if let some f := named.filter fun f => (findFun prog f).isSome then some (.value f)
  else if given.length != args.length then some (.pattern "a struct pattern with a part that names no field")
  else if let some s := named then some (.type s)
  else if t != .unknown && t != u then some (.pattern "a struct pattern of another type")
  else if given.eraseDups != given then some (.pattern "a struct pattern that names a field twice")
  else (given.find? fun f => (fieldOf prog u f).toOption.isNone).map (.member (typeName u))

/-- The type that the pattern of a case or a struct names, where the subject
has the type `u`: `Optional` alone, the name of a type with cases without its
parameters, or no type, is that of the subject. -/
def patternTy (env : TyEnv) (prog : Program) (t u : Ty) : Ty :=
  let named := match t with
    | .struct x => (casesOf? prog u).any (·.isNamed x)
    | _ => false
  if named || t == .unknown || t == .struct "Optional" && isOptionalTy u then u else env.collectionType prog false t

/-- The condition that the value at `p`, of the type `u`, has the case `c`,
and the places of what the case holds with their types. `parens` says whether
the pattern has parentheses, which only `Optional` leaves out for a case that
holds a value: then nothing is asked of that. With them, a type without cases
gives the case no type to be of (`untyped`); without them, the name is a
member that the type lacks. -/
def caseTest (prog : Program) (p : Place) (u : Ty) (c : Name) (parens : Bool) :
    Except CaseFault (Expr × List (Place × Ty)) := do
  if let some v := heldTy? prog u then
    let full : Expr := .call (methodCallee (typeName u) "__bool__") [.place p]
    if c == "some" then return (full, if parens then [(heldPlace p, v)] else [])
    if c == "none" then
      if parens then throw (.pattern "a value for a case that holds none")
      return (.unary .not full, [])
    throw (.member (typeName u) c)
  let some t := casesOf? prog u | throw (if parens && u != .bool then .untyped else .member (typeName u) c)
  let some sd := findStruct prog t.name | throw (.member (typeName u) c)
  let some k := t.cases.findIdx? (·.1 == c) | throw (.member (typeName u) c)
  if !t.union && parens then throw (.pattern "a value for a case that holds none")
  if t.union && !parens then throw (.pattern "a case of a union without parentheses")
  let held := sd.fields.filter fun (f, _) => isFieldOfCase c f
  pure (hasCase p k, held.map fun (f, v) => (heldAt p f, heldBy f v))

/-- The literal `e` as a value of the type `t`: two that round to one number are
one literal. -/
def literalAs (t : Ty) (e : Expr) : Expr :=
  match t, e with
  | .num t, .num (.literal x) => (Number.ofLiteral? t x).elim e .num
  | _, e => e

/-- The meaning of a pattern that asks whether the value of the type `t` at
`p` equals the literal `e`, with `==` before it or not. -/
def literalMeaning (p : Place) (t : Ty) (e : Expr) : PatternMeaning :=
  testing p (if isShared e then some (.literal (literalAs t e)) else none) (.binary .eq (.place p) e) (match e with
    | .bool b => if t == .bool then .case (toString b) else .literal e
    | _ => .literal e)

mutual
/-- The meaning of the pattern `e` for the value of the type `t` at the place
`p`, which the pattern reaches as `reach` says. -/
def patternMeaning (prog : Program) (env : TyEnv) (p : Place) (t : Ty) (reach : Reach) :
    Expr → PatternM PatternMeaning
  | .call "$any" [] => pure {}
  | .call "$equals" [e] =>
    pure (if isLiteral e then literalMeaning p t e else testing p none (.binary .eq (.place p) e) .some)
  | .call "$value" _ => throw (.pattern "an expression that is no pattern")
  | .call "$member" [e] =>
    match e with
    | .place (.field (.var x) c) =>
      if (env.lookup x).isNone && (x == "Optional" || x == "Bool" && t == .bool || prog.cases.any (·.isNamed x)) then do
        if t != .bool && patternTy env prog (.struct x) t != t then throw (.pattern "a case of another type")
        let (test, _) ← (caseTest prog p t c false : Except CaseFault _)
        pure (testingCase p c test {})
      else pure (testing p none (.binary .eq (.place p) e) .some)
    | e => pure (testing p none (.binary .eq (.place p) e) .some)
  | .call "$tuple" ps => do
    let some ts := tupleTypes? prog t | throw (.pattern "a tuple pattern for a value that is no tuple")
    if ts.length != ps.length then throw (.pattern "a tuple pattern of another length")
    let parts := ts.mapIdx fun i u => (Place.index p (.int i), u)
    let (m, ms) ← patternMeanings prog env reach.inside parts ps
    pure { m with matched := .parts ms }
  | .call "$struct" [.list .unknown []] => throw (.pattern "an expression that is no pattern")
  | .call "$struct" (.list u [] :: args) => do
    if let some what := structMismatch prog (patternTy env prog u t) t args then throw what
    fieldMeanings prog env p t reach.field args
  | .call "$case" [.list u [], .str c] => do
    if let some (e, _) := memberOfDType prog t c then
      return testing p none (.binary .eq (.place p) e) .some
    if patternTy env prog u t != t then throw (.pattern "a case of another type")
    let (test, _) ← (caseTest prog p t c false : Except CaseFault _)
    pure (testingCase p c test {})
  | .call "$case" [.list _ [], .str c, .int i] => do
    -- What is no case is asked for as a member of the type, if this has no cases.
    match (caseTest prog p t c false : Except CaseFault _) with
    | .ok (test, _) => pure (testingCase p c test {})
    | .error e =>
      if t == .bool || (casesOf? prog t).isSome then throw e
      let member := ((memberOfDType prog t c).map (·.1)).getD (.call memberQuestion [.int i, .list t []])
      pure (testing p none (.binary .eq (.place p) member) .some)
  | .call "$case()" (.list u [] :: .str c :: ps) => do
    if patternTy env prog u t != t then throw (.pattern "a case of another type")
    let (test, held) ← (caseTest prog p t c true : Except CaseFault _)
    if held.length != ps.length then throw (.pattern "a case with another number of values")
    let (m, _) ← patternMeanings prog env reach.inside held ps
    pure (testingCase p c test m)
  | .call "$elements" ps => do
    let star := ps.findIdx? (· matches .call "$star" _)
    if (ps.countP (· matches .call "$star" _)) > 1 then throw (.pattern "a list pattern with two starred parts")
    if let some ts := tupleTypes? prog t then
      -- The length of a tuple is known, and its parts have types of their own.
      if ps.any fun q => q matches .call "$star" [_] && q != .call "$star" [.call "$any" []] then throw .unsliced
      let fits := if star.isSome then ps.length ≤ ts.length + 1 else ps.length == ts.length
      let index (i : Nat) : Nat := if star.any (· < i) then ts.length + i - ps.length else i
      if ps.length > ts.length + 1 || !fits && ps.length > ts.length then throw (.pattern "a list pattern longer than the tuple")
      let parts := (List.range ps.length).map fun i => (Place.index p (.int (index i)), (ts[index i]?).getD .unknown)
      let (m, _) ← patternMeanings prog env reach.inside parts ps
      return { m with matched := .some, tests := if fits then m.tests else testNever p :: m.tests }
    let some u := sequenceElement? prog t | throw (sequenceFault prog false t)
    if !hasSlices t && ps.any fun q => q matches .call "$star" [_] && q != .call "$star" [.call "$any" []] then throw .unsliced
    let n := lengthOf p t
    let m ← elementMeanings prog env p t u reach.inside star ps.length 0 ps
    let least : Expr := .int (ps.length - if star.isSome then 1 else 0 : Nat)
    pure { m with
      tests := .holds p none (.binary (if star.isSome then .ge else .eq) n least) :: unshared m.tests
      matched := .some }
  | .call "$star" [_] => pure {}
  | .call "$or" [a, b] => do
    let x ← reach.alternative prog (← patternMeaning prog env p t reach a)
    let y ← reach.alternative prog (← patternMeaning prog env p t reach b)
    -- Names that differ are an error once the tests are read (#1595).
    if let .error fault := sameNames x.names y.names then
      return { x with tests := eitherOf none x.tests y.tests ++ [.holds p none (.call fault.callee [])] }
    let y := x.beside y
    let matched := .either x.matched y.matched
    let binds := (x.names ++ y.names).any fun c => !c.parts.isEmpty
    if !binds then
      return { tests := if x.tests.isEmpty then [] else eitherOf none x.tests y.tests, matched }
    let n ← get
    set (n + 1)
    let chosen (b : Bool) (c : PartChoice) : PartChoice := { c with chosen := (n, b) :: c.chosen }
    pure { tests := eitherOf (some n) x.tests y.tests, matched
           names := x.names.map (chosen true) ++ y.names.map (chosen false) }
  | .call "$as" [a, b] => do
    let m ← patternMeaning prog env p t reach a
    let name : PatternMeaning ← match patternName? b with
      | some x => reach.named prog x p t
      | none => pure {}
    pure { m with tests := name.tests ++ unshared m.tests, names := bothNames m.names name.names }
  | .call f [.int (.ofNat i)] =>
    match patternName? (.call f [.int i]) with
    | some x => reach.named prog x p t
    | none => throw (.pattern "an expression that is no pattern")
  | e =>
    if isLiteral e then pure (literalMeaning p t e) else throw (.pattern "an expression that is no pattern")

/-- The meanings of the patterns `ps` for the parts `parts`, in order: that
of all together, and which values each matches. -/
def patternMeanings (prog : Program) (env : TyEnv) (reach : Reach) (parts : List (Place × Ty)) :
    List Expr → PatternM (PatternMeaning × List Matched)
  | [] => pure ({}, [])
  | e :: es => do
    let (p, t) := parts.headD (.var "_", .unknown)
    let m ← patternMeaning prog env p t reach e
    let (rest, ms) ← patternMeanings prog env reach parts.tail es
    pure ({ tests := m.tests ++ rest.tests, names := bothNames m.names rest.names
            matched := if (Matched.parts (m.matched :: ms)).refutable then .some else .all }, m.matched :: ms)

/-- The meaning of the patterns `args` of the struct of the type `t` at `p`,
each of a field that it names. -/
def fieldMeanings (prog : Program) (env : TyEnv) (p : Place) (t : Ty) (reach : Reach) :
    List Expr → PatternM PatternMeaning
  | [] => pure { matched := .parts ((fieldNames prog t).map fun _ => .all) }
  | .call f [e] :: es => do
    let x := (patternField? f).getD ""
    let u := (fieldOf prog t x).toOption.getD .unknown
    let m ← patternMeaning prog env (.field p x) u reach e
    let rest ← fieldMeanings prog env p t reach es
    let matched := match rest.matched with
      | .parts ms => .parts (((fieldNames prog t).zip ms).map fun (g, n) => if g == x then m.matched else n)
      | n => n
    pure { tests := m.tests ++ rest.tests, names := bothNames m.names rest.names, matched }
  | _ :: _ => throw (.pattern "a struct pattern with a part that names no field")

/-- The meaning of the patterns after the first `i` of the `n` that a list
pattern has for the sequence at `p` of elements of the type `u`, which it
reaches as `reach` says when no getter of a struct gives them. -/
def elementMeanings (prog : Program) (env : TyEnv) (p : Place) (t u : Ty) (reach : Reach)
    (star : Option Nat) (n i : Nat) : List Expr → PatternM PatternMeaning
  | [] => pure {}
  | .call "$star" [e] :: es => do
    let named := (patternName? e).filter fun _ => !(t matches .struct _)
    let m : PatternMeaning ← match named with
      | some x => pure { names := [{ parts := [restPart p t x i (n - i - 1)] }] }
      | none => if e matches .call "$any" [] then pure {} else do
        let value := restValue p t i (n - i - 1)
        let h ← hiddenRead
        let (made, u) := inferExpr prog env .unknown value
        let (u, r) := (u.getD .unknown, Reach.read h value (env.makesNew prog made) true)
        r.reading prog u (← patternMeaning prog (env.push h u) (.var h) u r e)
    let rest ← elementMeanings prog env p t u reach star n (i + 1) es
    pure { tests := m.tests ++ rest.tests, names := bothNames m.names rest.names, matched := .some }
  | e :: es => do
    let q := patternElement p t star n i
    let m ← if !(t matches .struct _) || !(← read) then patternMeaning prog env q u reach e else do
      let h ← hiddenRead
      let r := Reach.read h (.place q) (env.makesNew prog (inferExpr prog env .unknown (.place q)).1) true
      r.reading prog u (← patternMeaning prog (env.push h u) (.var h) u r e)
    let rest ← elementMeanings prog env p t u reach star n (i + 1) es
    pure { tests := m.tests ++ rest.tests, names := bothNames m.names rest.names, matched := .some }
end

end MojoGrimoire.Parse
