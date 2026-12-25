import MojoGrimoire.Comptime.MadeStructs
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.Matching
import MojoGrimoire.Comptime.ExpectedMembers
import MojoGrimoire.Comptime.TypeComparison

/-!
What a pattern for the payload of a case, for a struct or for a sequence asks
of a constant, and the constants that its names stand for (#1810).

A `match` of the running program answers both: the constant matches when a
function that matches it returns `True`, and a name stands for what such a
function returns. So a pattern of compile-time code means what it means in the
running program (`tests/sweep/comptime-match/README.md`). In the pass that
checks every declaration, that `match` stands before the statement, and the
answers are values that are not known.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

mutual
/-- The pattern `p` with no name but the one with the number `i`, if it is
given: the first name of the pattern, of the kind `k`. -/
def onlyName (k : BindingKind) (i : Option Nat) (p : Expr) : Expr :=
  match p with
  | .call f [.int (.ofNat j)] =>
    if (patternName? (.call f [.int j])).isNone then .call f [.int j]
    else if i == some j then .call k.callee [.int 0] else .call "$any" []
  | .call f ps => if f == "$equals" || f == "$member" then .call f ps else .call f (onlyNames k i ps)
  | p => p

/-- `onlyName` for each of the patterns `ps`. -/
def onlyNames (k : BindingKind) (i : Option Nat) : List Expr → List Expr
  | [] => []
  | p :: ps => onlyName k i p :: onlyNames k i ps
end

mutual
/-- Whether the name with the number `i` stands for something in an element of
a sequence that the pattern `p` looks at. -/
def namesElement (i : Nat) : Expr → Bool
  | .call "$elements" ps => (patternNamesIn ps).any (·.2 == i)
  | .call _ ps => anyNamesElement i ps
  | _ => false

/-- `namesElement` for one of the patterns. -/
def anyNamesElement (i : Nat) : List Expr → Bool
  | [] => false
  | p :: ps => namesElement i p || anyNamesElement i ps
end

/-- The statement that runs `inner` when the value `v` matches the pattern
`p`, whose names `inner` declares first. -/
def matchingOne (v p : Expr) (inner : List Stmt) : Stmt :=
  .ifElse (.call "$match" [v]) [.ifElse (.call "$of" [p]) inner []] []

/-- The statement that matches the value `v` with the pattern `p` and declares
all of its names. -/
def matchingAll (v p : Expr) : Stmt :=
  let count := (patternNames p).foldl (fun n (_, i) => max n (i + 1)) 0
  matchingOne v p ((List.range count).map (fun i => bindName .plain s!"$part{i}" i) ++ [.pass])

/-- The function of the program that is told from others by `key`, returns a `t`
and has the body `body`: the one that was made before, if one was. -/
def hiddenFunction (key : String) (t : Ty) (body : List Stmt) : M Expr := do
  if let some f := (← get).instances.lookup key then return .call f []
  let f ← freshName "matched"
  modify fun st => { st with
    instances := (key, f) :: st.instances
    out := { st.out with funs := st.out.funs ++ [{ name := f, params := [], result := t, body }] } }
  pure (.call f [])

/-- The value that a pattern looks at when it stands for the constant `m`, as the
running program has it; none for a type. -/
def matchedValue? (r : Reader) (m : Meaning) : M (Option Expr) := do
  let .value v t := m | return none
  if t == dtypeTy then some <$> runningDType r v else pure (some v)

/-- Whether the patterns `ps` together match every value of the type of the
constant `e` (`coversCall`). -/
def coversEvery (r : Reader) (sc : Scope) (e : Expr) (ps : List Expr) : M Bool := do
  let some v ← matchedValue? r (← r.meaning sc .unknown e) | return false
  if (markIn? [v]).isSome then return false
  let ps ← ps.mapM (r.expr sc)
  let some (t, _) ← typeWhere (← get).out (declScope sc.within.name) id .unknown v | return false
  let st ← get
  -- Inference declares the types of tuples and of optional values.
  let prog := st.ready.elim st.out (·.named)
  match (ps.mapM (patternMeaning prog { vars := [], resolved := [] } (.var subjectName) t .whole)).run false |>.run 0 with
  | .ok (ms, _) => pure (covered prog t (ms.map (·.matched)))
  | .error _ => pure false

/-- The answer to a question about the constant that is the first of `args` and
the pattern that is the second, if `f` is the callee of one: whether it matches
(`asksCall`), or what a name of the pattern stands for (`namedCall`), or whether
all patterns after the first together match every value (`coversCall`). -/
def patternAnswer? (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (Option Expr) := do
  if f == tupleCall && sc.static then noTypesInTuple r sc args
  let sc := { sc with static := true }
  if f == coversCall then
    let e :: ps := args | return none
    return some (.bool (← coversEvery r sc e ps))
  if f != asksCall && f != namedCall then return none
  let e :: p :: number := args | return none
  let some v ← matchedValue? r (← r.meaning sc .unknown e) | reject sc (.typeMismatch (.struct "AnyType") .unknown)
  if (markIn? [v]).isSome then return some v
  let (sc, p) ← patternMembers r sc (matchingAll v) p
  let p ← r.expr sc p
  if let some mark := markIn? [p] then return some mark
  let text := s!"{Print.exprText 0 v} is {Print.exprText 0 p}"
  let checking := (← get).checking
  match number with
  | [.int i] =>
    let x : Name := "$part"
    let bound (k : BindingKind) (rest : List Stmt) : List Stmt :=
      [matchingOne v (onlyName k (some i.toNat) p) (bindName k x 0 :: rest)]
    let out := (← get).out
    let some (t, _) ← typeWhere out (declScope sc.within.name) (bound .var) .unknown (.place (.var x))
      | some <$> erroneous sc .failedEvaluation
    -- No part of a sequence moves out of it.
    let copied := namesElement i.toNat p && conformsTo out t "Copyable" && !conformsTo out t "ImplicitlyCopyable"
    -- The rest of a sequence is a view, which stands for a list here.
    let (t, value) : Ty × Expr := match t with
      | .listIter u (.view _) => (.list u, .listInit u [.place (.var x)])
      | t => (t, if copied then .method (.var x) "copy" [] else .transfer (.var x))
    if checking then return some (← symbolFor (.other s!"{text} {i}") t)
    some <$> hiddenFunction s!"{text} {i}" (writtenTy t) (bound (if copied then .plain else .var) [.ret (some value)] ++ stubBody)
  | _ =>
    if checking then return some (← symbolFor (.other text) .bool)
    some <$> hiddenFunction text .bool [matchingOne v (onlyName .plain none p) [.ret (some (.bool true))], .ret (some (.bool false))]

/-- Checks that the pattern `p` is one for the constant `e` (`fitsCall`). -/
def checkFits (r : Reader) (sc : Scope) (e p : Expr) : M Unit := do
  unless (← get).checking do return
  let sc := { sc with static := true }
  let m ← r.meaning sc .unknown e
  if m matches .type _ then if let some error := typePatternError? p then reject sc error
  let some v ← matchedValue? r m | return
  if (markIn? [v]).isSome then return
  let (sc, p) ← patternMembers r sc (matchingAll v) p
  addExtra (matchingAll v (← r.expr sc p))

end MojoGrimoire.Comptime
