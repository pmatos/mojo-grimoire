import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.ListPatterns
import MojoGrimoire.Parse.InferExpr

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

/-- What tests of one part share: they ask which case it has, or for a
literal that it equals. -/
inductive TestKey where
  | case (c : Name)
  | literal (e : Expr)
  deriving BEq

/-- One test of a pattern: the condition `test` on the place `part`, which
neighbouring cases may share when it has a key; or alternatives, of which the
first that matches is chosen, and remembered in the hidden variable numbered
`choice`, if there is one. -/
inductive PatternTest where
  | holds (part : Place) (key : Option TestKey) (test : Expr)
  | either (choice : Option Nat) (p q : List PatternTest)

/-- The names of a pattern in the case that the hidden variables of its
alternatives have the values `chosen`. -/
structure PartChoice where
  chosen : List (Nat × Bool) := []
  parts : List Part := []

/-- Which values a pattern matches, as far as coverage looks at it: all, those
of one case, those whose parts each match, or those of either of two. `some`
stands for values that no case tells apart, `within c` for some of those of the
case `c`, and `literal e` for those equal to the literal `e`. -/
inductive Matched where
  | all
  | some
  | within (c : Name)
  | literal (e : Expr)
  | case (c : Name)
  | parts (ps : List Matched)
  | either (p q : Matched)

/-- Whether the expression `e` is a literal that a pattern can be. -/
def isLiteral (e : Expr) : Bool :=
  (constantArg e || e matches .str _ | .unary .neg (.num _)) && !(e matches .call ..)

mutual
/-- The test, where a question about the subject in `p` is one about the
literal `value`, if the subject is one: a literal compares with other values
than a number or a string that a variable holds. -/
def PatternTest.literally (p : Place) (value : Option Expr) : PatternTest → PatternTest
  | .holds q k e => match value, e with
    | some v, .binary .eq (.place r) x => .holds q k (if r == p && isLiteral v then .binary .eq v x else e)
    | _, _ => .holds q k e
  | .either n ps qs => .either n (PatternTest.allLiterally p value ps) (PatternTest.allLiterally p value qs)

/-- `PatternTest.literally` for each of the tests. -/
def PatternTest.allLiterally (p : Place) (value : Option Expr) : List PatternTest → List PatternTest
  | [] => []
  | t :: ts => t.literally p value :: PatternTest.allLiterally p value ts
end

/-- What a pattern means for a subject. -/
structure PatternMeaning where
  tests : List PatternTest := []
  names : List PartChoice := [{}]
  matched : Matched := .all

/-- The analysis of a pattern: the number of hidden variables so far, and
what is wrong with the pattern, if anything is. -/
abbrev PatternM := StateT Nat (Except CaseFault)

/-- The names of two patterns that both match. -/
def bothNames (ps qs : List PartChoice) : List PartChoice :=
  ps.flatMap fun p => qs.map fun q => ⟨p.chosen ++ q.chosen, p.parts ++ q.parts⟩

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

/-- The tests `ts`, none of which other cases share. -/
def unshared (ts : List PatternTest) : List PatternTest :=
  ts.map fun
    | .holds p _ e => .holds p none e
    | t => t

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

/-- The meaning of a pattern that asks whether the value of the type `t` at
`p` equals the literal `e`, with `==` before it or not. -/
def literalMeaning (p : Place) (t : Ty) (e : Expr) : PatternMeaning :=
  testing p (some (.literal e)) (.binary .eq (.place p) e) (match e with
    | .bool b => if t == .bool then .case (toString b) else .literal e
    | _ => .literal e)

mutual
/-- The meaning of the pattern `e` for the value of the type `t` at the place
`p`. `element` says whether a name for it is a use of the subject
(`Part`). -/
def patternMeaning (prog : Program) (env : TyEnv) (p : Place) (t : Ty) (element : Bool) :
    Expr → PatternM PatternMeaning
  | .call "$any" [] => pure {}
  | .call "$equals" [e] =>
    pure (if isLiteral e then literalMeaning p t e else testing p none (.binary .eq (.place p) e) .some)
  | .call "$value" _ => throw (.pattern "an expression that is no pattern")
  | .call "$member" [e] =>
    match e with
    | .place (.field (.var x) c) =>
      if (env.lookup x).isNone && (x == "Optional" || prog.cases.any (·.isNamed x)) then do
        if patternTy env prog (.struct x) t != t then throw (.pattern "a case of another type")
        let (test, _) ← (caseTest prog p t c false : Except CaseFault _)
        pure (testingCase p c test {})
      else pure (testing p none (.binary .eq (.place p) e) .some)
    | e => pure (testing p none (.binary .eq (.place p) e) .some)
  | .call "$tuple" ps => do
    let some ts := tupleTypes? prog t | throw (.pattern "a tuple pattern for a value that is no tuple")
    if ts.length != ps.length then throw (.pattern "a tuple pattern of another length")
    let parts := ts.mapIdx fun i u => (Place.index p (.int i), u)
    let (m, ms) ← patternMeanings prog env true parts ps
    pure { m with matched := .parts ms }
  | .call "$struct" [.list .unknown []] => throw (.pattern "an expression that is no pattern")
  | .call "$struct" (.list u [] :: args) => do
    if let some what := structMismatch prog (patternTy env prog u t) t args then throw what
    fieldMeanings prog env p t element args
  | .call "$case" [.list u [], .str c] => do
    if let some (e, _) := memberOfDType prog t c then
      return testing p none (.binary .eq (.place p) e) .some
    if patternTy env prog u t != t then throw (.pattern "a case of another type")
    let (test, _) ← (caseTest prog p t c false : Except CaseFault _)
    pure (testingCase p c test {})
  | .call "$case()" (.list u [] :: .str c :: ps) => do
    if patternTy env prog u t != t then throw (.pattern "a case of another type")
    let (test, held) ← (caseTest prog p t c true : Except CaseFault _)
    if held.length != ps.length then throw (.pattern "a case with another number of values")
    let (m, _) ← patternMeanings prog env true held ps
    pure (testingCase p c test m)
  | .call "$elements" ps => do
    if let some ts := (tupleTypes? prog t).filter (·.length == ps.length) then
      if !ps.any (· matches .call "$star" _) then
        let parts := ts.mapIdx fun i u => (Place.index p (.int i), u)
        let (m, _) ← patternMeanings prog env true parts ps
        return { m with matched := .some }
    let star := ps.findIdx? (· matches .call "$star" _)
    if (ps.countP (· matches .call "$star" _)) > 1 then throw (.pattern "a list pattern with two starred parts")
    let some u := sequenceElement? prog t | throw (.pattern "a list pattern for a value that is no sequence")
    let n := lengthOf p t
    let m ← elementMeanings prog env p t u star ps.length 0 ps
    let least : Expr := .int (ps.length - if star.isSome then 1 else 0 : Nat)
    pure { m with
      tests := .holds p none (.binary (if star.isSome then .ge else .eq) n least) :: unshared m.tests
      matched := .some }
  | .call "$or" [a, b] => do
    let x ← patternMeaning prog env p t element a
    let y ← patternMeaning prog env p t element b
    (sameNames x.names y.names : Except CaseFault Unit)
    let matched := .either x.matched y.matched
    let binds := (x.names ++ y.names).any fun c => !c.parts.isEmpty
    if !binds then
      return { tests := if x.tests.isEmpty then [] else [.either none x.tests y.tests], matched }
    let n ← get
    set (n + 1)
    let chosen (b : Bool) (c : PartChoice) : PartChoice := { c with chosen := (n, b) :: c.chosen }
    pure { tests := [.either (some n) x.tests y.tests], matched
           names := x.names.map (chosen true) ++ y.names.map (chosen false) }
  | .call "$as" [a, b] => do
    let m ← patternMeaning prog env p t element a
    let name := match patternName? b with
      | some (k, i) => [{ parts := [{ index := i, kind := k, place := p, ty := t, element }] }]
      | none => [{}]
    pure { m with tests := unshared m.tests, names := bothNames m.names name }
  | .call f [.int (.ofNat i)] =>
    match patternName? (.call f [.int i]) with
    | some (k, i) => pure { names := [{ parts := [{ index := i, kind := k, place := p, ty := t, element }] }] }
    | none => throw (.pattern "an expression that is no pattern")
  | e =>
    if isLiteral e then pure (literalMeaning p t e) else throw (.pattern "an expression that is no pattern")

/-- The meanings of the patterns `ps` for the parts `parts`, in order: that
of all together, and which values each matches. -/
def patternMeanings (prog : Program) (env : TyEnv) (element : Bool) (parts : List (Place × Ty)) :
    List Expr → PatternM (PatternMeaning × List Matched)
  | [] => pure ({}, [])
  | e :: es => do
    let (p, t) := parts.headD (.var "_", .unknown)
    let m ← patternMeaning prog env p t element e
    let (rest, ms) ← patternMeanings prog env element parts.tail es
    pure ({ tests := m.tests ++ rest.tests, names := bothNames m.names rest.names
            matched := if (Matched.parts (m.matched :: ms)).refutable then .some else .all }, m.matched :: ms)

/-- The meaning of the patterns `args` of the struct of the type `t` at `p`,
each of a field that it names. -/
def fieldMeanings (prog : Program) (env : TyEnv) (p : Place) (t : Ty) (element : Bool) :
    List Expr → PatternM PatternMeaning
  | [] => pure { matched := .parts ((fieldNames prog t).map fun _ => .all) }
  | .call f [e] :: es => do
    let x := (patternField? f).getD ""
    let u := (fieldOf prog t x).toOption.getD .unknown
    let m ← patternMeaning prog env (.field p x) u element e
    let rest ← fieldMeanings prog env p t element es
    let matched := match rest.matched with
      | .parts ms => .parts (((fieldNames prog t).zip ms).map fun (g, n) => if g == x then m.matched else n)
      | n => n
    pure { tests := m.tests ++ rest.tests, names := bothNames m.names rest.names, matched }
  | _ :: _ => throw (.pattern "a struct pattern with a part that names no field")

/-- The meaning of the patterns after the first `i` of the `n` that a list
pattern has for the sequence at `p` of elements of the type `u`. -/
def elementMeanings (prog : Program) (env : TyEnv) (p : Place) (t u : Ty) (star : Option Nat)
    (n i : Nat) : List Expr → PatternM PatternMeaning
  | [] => pure {}
  | .call "$star" [e] :: es => do
    let m : PatternMeaning ← match patternName? e with
      | some (k, x) => pure { names := [{ parts := [restPart p t (k, x) i (n - i - 1)] }] }
      | none => if e matches .call "$any" [] then pure {} else throw (.pattern "a pattern for the rest of a list")
    let rest ← elementMeanings prog env p t u star n (i + 1) es
    pure { tests := m.tests ++ rest.tests, names := bothNames m.names rest.names, matched := .some }
  | e :: es => do
    let m ← patternMeaning prog env (patternElement p t star n i) u true e
    let rest ← elementMeanings prog env p t u star n (i + 1) es
    pure { tests := m.tests ++ rest.tests, names := bothNames m.names rest.names, matched := .some }
end

/-- A value as coverage tells it apart from others: by its case, or by those
of its parts. -/
inductive CaseValue where
  | case (c : Name)
  | parts (vs : List CaseValue)

mutual
/-- Whether a pattern that matches the values `m` matches the value `v`. -/
def Matched.covers : Matched → CaseValue → Bool
  | .all, _ => true
  | .some, _ | .within _, _ | .literal _, _ => false
  | .case c, .case d => c == d
  | .parts ps, .parts vs => Matched.coversAll ps vs
  | .parts ps, _ => !Matched.anyRefutable ps
  | .either p q, v => p.covers v || q.covers v
  | _, _ => false

/-- Whether each pattern of `ps` matches the value of `vs` in its place. -/
def Matched.coversAll : List Matched → List CaseValue → Bool
  | p :: ps, v :: vs => p.covers v && Matched.coversAll ps vs
  | _, _ => true
end

mutual
/-- Whether a pattern that matches the values `m` may match the value `v`. -/
def Matched.reaches : Matched → CaseValue → Bool
  | .case c, .case d | .within c, .case d => c == d
  | .parts ps, .parts vs => Matched.reachesAll ps vs
  | .either p q, v => p.reaches v || q.reaches v
  | _, _ => true

/-- Whether each pattern of `ps` may match the value of `vs` in its place. -/
def Matched.reachesAll : List Matched → List CaseValue → Bool
  | p :: ps, v :: vs => p.reaches v && Matched.reachesAll ps vs
  | _, _ => true
end

/-- The literals that the values `m` are equal to, if each is equal to one. -/
def Matched.literals? : Matched → Option (List Expr)
  | .literal e => Option.some [e]
  | .either p q => do pure ((← p.literals?) ++ (← q.literals?))
  | _ => none

/-- The number of combinations of cases that coverage looks at. -/
def coverageLimit : Nat := 1024

/-- The combinations of cases that the values of the type `t` have, if it is
`Bool`, a type with cases, or a tuple or struct built from such types alone,
and there are at most `coverageLimit` of them. `fuel` bounds how deep it
nests. -/
def caseValues? (prog : Program) : Nat → Ty → Option (List CaseValue)
  | 0, _ => none
  | fuel + 1, t =>
    let product (ts : List Ty) : Option (List CaseValue) := do
      let vss ← ts.mapM (caseValues? prog fuel)
      guard (vss.foldl (· * ·.length) 1 ≤ coverageLimit)
      pure ((vss.foldr (fun vs rest => vs.flatMap fun v => rest.map (v :: ·)) [[]]).map .parts)
    if t == .bool then some [.case "true", .case "false"]
    else if (heldTy? prog t).isSome then some [.case "some", .case "none"]
    else if let some k := casesOf? prog t then some (k.cases.map fun (c, _) => .case c)
    else match tupleTypes? prog t with
      | some ts => product ts
      | none => match t with
        | .struct s => do product ((← findStruct prog s).fields.map (·.2))
        | _ => none

/-- Whether patterns that match the values `ms` cover every value of the type
`t`: one matches everything, or each combination of cases has one. -/
def covered (prog : Program) (t : Ty) (ms : List Matched) : Bool :=
  ms.any (!·.refutable) || (caseValues? prog 32 t).any fun vs => vs.all fun v => ms.any (·.covers v)

/-- Whether a case that matches the values `m` can never run after others that
match the values `ms`, which cover each combination of cases that it may
match. -/
def neverMatches (prog : Program) (t : Ty) (ms : List Matched) (m : Matched) : Bool :=
  ms.any (!·.refutable) ||
    (caseValues? prog 32 t).any fun vs => vs.all fun v => !m.reaches v || ms.any (·.covers v)

/-- Whether each literal that the values `m` are equal to is one of those that
the values `ms` are. A case for `m` after others for `ms` is tested, but its
block never runs. -/
def repeatsLiterals (ms : List Matched) (m : Matched) : Bool :=
  m.literals?.any (·.all (ms.filterMap (·.literals?)).flatten.contains)

end MojoGrimoire.Parse
