import MojoGrimoire.Parse.Loops
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Parse.IteratorNames
import MojoGrimoire.Check.NoCopy

/-!
The steps by which a loop takes an element from an iterator, and those of the
functions of `std.itertools` (#1825).

Each of these functions changes the steps of the iterator below it. One that
leaves elements out, or ends early, does so inside the round, and leaves it
in the way that `Exit` says.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The loop `l` over a value of the type `t` whose name `x` stands for an element that is a function
or an index (`TyEnv.elements`), or for a tuple with one that an iterator makes, if it does. -/
def ForLoop.functions (l : ForLoop) (prog : Program) (t : Ty) (x : Name) : ForLoop :=
  -- What `reversed` gives is an index, and an entry of a dictionary has no name for its value.
  let isEntry (u : Ty) := match u with
    | .struct s => s.startsWith "DictEntry[" && (s.splitOn machineIndexName).length > 1
    | _ => false
  let apart (u : Ty) := standsApart u && !(u == indexTy && t matches .listIter _ .backward)
  let held (u : Ty) := (iteratorElement? prog t).isSome && ((tupleTypes? prog u).getD []).any standsApart
  if (l.inner.lookup x).any fun u => apart u || held u || isEntry u then
    { l with inner := { l.inner with elements := x :: l.inner.elements } }
  else l

/-- The element of the type `t` that the variable `x` refers to, for an iterator that owns what it gives: a copy,
or the value itself for one that has none, as a function. -/
def seenElement (t : Ty) (x : Name) : Expr := if noAttributes t then .place (.var x) else .copy (.var x)

/-- The steps by which a loop takes one element from an iterator: `setup`
before the loop, then in each round `more`, whether the first list below has
another element, `take`, and then the expression `got`, which makes the
element, of the type `elem`: a copy, a value moved out, or a new tuple.
`env` has the names of the setup, and `names` are those that
`take` declares. -/
structure Steps where
  setup : List Stmt
  more : Expr
  take : List Stmt
  got : Expr
  elem : Ty
  env : TyEnv
  names : List (Name × Ty)

/-- The steps `s` with the element made and kept in a new variable, from
which it moves on. -/
def Steps.held (s : Steps) : Steps :=
  let x := "$got" ++ toString (s.env.vars.length + s.names.length)
  { s with take := s.take ++ [.decl x s.elem (some s.got)], got := .transfer (.var x), names := (x, s.elem) :: s.names }

/-- The steps `s` with the element made and then moved `n` times. The use of
it after that moves it once more. -/
def Steps.moved (s : Steps) (n : Nat) : Steps := n.fold (init := s.held) fun _ _ s => s.held

/-- The place where the element of the steps `s` is, once a variable keeps it
(`Steps.held`). -/
def Steps.place? (s : Steps) : Option Place :=
  match s.got with
  | .transfer p => some p
  | _ => none

/-- The steps `s` with a new variable of the type `t` before the loop, whose
name starts with `x` and whose value is `e`, and the variable. -/
def Steps.withVar (s : Steps) (x : Name) (t : Ty) (e : Expr) : Steps × Place :=
  let y := x ++ toString s.env.vars.length
  ({ s with setup := s.setup ++ [.decl y t (some e)], env := s.env.push y t }, .var y)

/-- How a round ends that finds no element. The first iterator of a loop
starts the round again, which then finds that `more` does not hold. In a later
part of a `zip`, where `first` does not hold, the loop ends. -/
def exitRound (first : Bool) : Stmt := .loopExit (if first then .continueLoop else .breakLoop)

/-- The statement that lowers the number at `p` by one. -/
def countedDown (p : Place) : Stmt := .assign p (.binary .sub (.place p) (.int 1))

/-- `take(it, n)`, where `s` are the steps of `it`: at most `n` elements. -/
def Steps.taking (s : Steps) (n : Expr) : Steps :=
  let (s, left) := (s.moved 1).withVar "$left" .int n
  { s with more := .binary .and (.binary .gt (.place left) (.int 0)) s.more, take := s.take ++ [countedDown left] }

/-- `drop(it, n)`, where `s` are the steps of `it`. The first round takes the
elements that are left out, each of which moves once and then dies. -/
def Steps.dropping (s : Steps) (n : Expr) (first : Bool) : Steps :=
  let (s, left) := (s.moved 0).withVar "$left" .int n
  let (s, ended) := s.withVar "$ended" .bool (.bool false)
  let skipped := "$skipped" ++ toString s.env.vars.length
  { s with
    more := .unary .not (.place ended)
    take := .whileLoop (.binary .and (.binary .gt (.place left) (.int 0)) s.more)
        (s.take ++ [Stmt.decl skipped s.elem (some s.got), countedDown left]) ::
      .ifElse (.unary .not s.more) [.assign ended (.bool true), exitRound first] [] :: s.take }

/-- `take_while(it, p)`, where `s` are the steps of `it` and `fn` is `p`, of
the type `f`: the elements before the first that `p` refuses, which dies. -/
def Steps.takingWhile (s : Steps) (f : Ty) (fn : Expr) (first : Bool) : Option Steps := do
  let s := s.moved 1
  let p ← s.place?
  let (s, fn) := s.withVar "$function" f fn
  let (s, ended) := s.withVar "$ended" .bool (.bool false)
  pure { s with
    more := .binary .and (.unary .not (.place ended)) s.more
    take := s.take ++ [.ifElse (.callValue f (.place fn) [.place p]) []
      [.assign ended (.bool true), exitRound first]] }

/-- `drop_while(it, p)`, as `takingWhile`: the elements from the first that `p`
refuses on. One that is left out starts the round again, so this is only for
the first iterator of a loop. -/
def Steps.droppingWhile (s : Steps) (f : Ty) (fn : Expr) : Option Steps := do
  let s := s.moved 1
  let p ← s.place?
  let (s, fn) := s.withVar "$function" f fn
  let (s, leaving) := s.withVar "$leaving" .bool (.bool true)
  pure { s with
    take := s.take ++ [.ifElse (.place leaving)
      [.ifElse (.callValue f (.place fn) [.place p]) [.loopExit .continueLoop] [.assign leaving (.bool false)]] []] }

/-- `count(start, step)`: numbers without end. -/
def countingSteps (env : TyEnv) (used : List (Name × Ty)) (start step : Expr) : Steps :=
  let s : Steps := { setup := [], more := .bool true, take := [], got := .int 0, elem := .int, env, names := used }
  let (s, next) := s.withVar "$count" .int start
  let (s, step) := s.withVar "$step" .int step
  let n := "$got" ++ toString (s.env.vars.length + s.names.length)
  { s with
    take := [.decl n .int (some (.place next)), .assign next (.binary .add (.place next) (.place step))]
    got := .place (.var n), names := (n, .int) :: s.names }

/-- The names of the variables that hold what `repeat` repeats, before their
numbers. -/
def repeatedNames : List Name := ["$value", "$copied", "$moved", "$repeated"]

/-- `repeat(x, times=n)` of the value at `x`, of the type `t`: copies of a copy
that the iterator keeps. -/
def repeatingSteps (env : TyEnv) (used : List (Name × Ty)) (x n : Expr) (t : Ty) : Steps :=
  let s : Steps := { setup := [], more := .bool true, take := [], got := x, elem := t, env, names := used }
  let (s, value) := match x with
    | .place p => (s, p)
    | x => s.withVar "$value" t x
  let (s, made) := s.withVar "$copied" t (.copy value)
  let (s, moved) := s.withVar "$moved" t (.transfer made)
  -- The value is used until here, so what held it may die now.
  let s := { s with setup := s.setup ++ [Stmt.discard (.place value)] }
  let (s, kept) := s.withVar "$repeated" t (.transfer moved)
  let (s, left) := s.withVar "$left" .int n
  { s with more := .binary .gt (.place left) (.int 0), take := [countedDown left], got := .copy kept }

/-- The steps `s` of an iterator that can start again, with the statements that
do so. What changes in the setup are numbers, whose first values new variables
keep. An iterator that leaves elements out or ends early is none of these, and
neither is one that gives away what it owns. -/
def Steps.restarting (s : Steps) : Option (Steps × List Stmt) := do
  guard (!s.take.any (· matches .ifElse .. | .whileLoop ..))
  s.setup.foldlM (init := (s, [])) fun (s, again) st => match st with
    | .decl x t _ =>
      if t matches .fn .. || x.startsWith "$iterable" then some (s, again)
      -- A copy of what `repeat` keeps shows for a value of the program's type.
      else if repeatedNames.any (x.startsWith ·) then if t matches .struct _ then none else some (s, again)
      else if (rangeType? t).isSome || t == .int || t == .bool then
        let (s, kept) := s.withVar "$start" t (.copy (.var x))
        some (s, again ++ [.assign (.var x) (.copy kept)])
      else none
    | .discard _ | .refDecl .. => some (s, again)
    | _ => none

/-- `cycle(it)`, where `s` are the steps of `it`: its elements again and again,
or none when it has none. -/
def Steps.cycling (s : Steps) (first : Bool) : Option Steps := do
  let (s, again) ← s.restarting
  let (s, ended) := (s.moved 1).withVar "$ended" .bool (.bool false)
  pure { s with
    more := .unary .not (.place ended)
    take := .ifElse (.unary .not s.more) again [] ::
      .ifElse (.unary .not s.more) [.assign ended (.bool true), exitRound first] [] :: s.take }

/-- What gives the steps of an iterator after others, whose variables are in
the environment and the list. -/
abbrev StepMaker := TyEnv → List (Name × Ty) → Option Steps

/-- The steps `s`, which make the values `parts` in each round, with each of
these moved to a new variable, `n` times over. -/
def Steps.movingParts (s : Steps) (parts : List (Expr × Ty)) (n : Nat) : Steps × List (Expr × Ty) :=
  n.fold (init := (s, parts)) fun _ _ (s, parts) =>
    parts.foldl (init := (s, [])) fun (s, moved) (e, t) =>
      let s := { s with got := e, elem := t }.held
      (s, moved ++ [(s.got, t)])

/-- Expressions that use all that the steps `s` walk, and change nothing: the
lists that they refer to and what the next element comes from. -/
def Steps.uses (s : Steps) : List Expr :=
  s.more :: s.setup.filterMap fun
    | .refDecl x _ => if x.startsWith "$items" then some (.method (.var x) "$positions" []) else none
    | _ => none

/-- What a `product` does: its steps, but for the tuple and for the variables
`kept`, which it has before the loop too, expressions that use all that it
holds, the statements that start it again, if there are such, and the parts of
its tuple, each with its type. -/
structure ProductSteps where
  steps : Steps
  kept : List Stmt
  held : List Expr
  again : Option (List Stmt)
  parts : List (Expr × Ty)

/-- `product` of the iterators `makers`. The element of the first one is kept
in a list of one, and copied for each element of the product of the others. It
dies when the next one is there, or when there is none. When the others have no
element for two of the first one, the product ends. -/
def productSteps (first : Bool) : List StepMaker → TyEnv → List (Name × Ty) → Option ProductSteps
  | [], _, _ => none
  | [last], env, used => do
    let (s, again) ← (← last env used).restarting
    let s := s.moved 0
    pure ⟨s, [], s.uses, again, [(s.got, s.elem)]⟩
  | maker :: makers, env, used => do
    let a ← maker env used
    let (a, againA) := match a.restarting with
      | some (a, again) => (a, some again)
      | none => (a, none)
    let a := a.moved 1
    let inner ← productSteps first makers a.env a.names
    let againB ← inner.again
    let (b, parts) := inner.steps.movingParts inner.parts (if makers.length > 1 then 2 else 1)
    let (s, kept) := { b with setup := [] }.withVar "$held" (.list a.elem) (.list (.list a.elem) [])
    let (s, ended) := s.withVar "$ended" .bool (.bool false)
    let empty := Expr.binary .eq (.method kept "__len__" []) (.int 0)
    let c := "$got" ++ toString (s.env.vars.length + s.names.length)
    let next := a.take ++ .expr (.method kept "clear" []) :: .expr (.method kept "append" [a.got]) :: againB
    let advance := Stmt.ifElse a.more next [.expr (.method kept "clear" []), .assign ended (.bool true)]
    let own := s.setup
    let s := { s with
      setup := a.setup ++ b.setup
      more := .unary .not (.place ended)
      take := .ifElse empty [advance] [] ::
        .ifElse (.binary .and (.unary .not (.place ended)) (.unary .not b.more)) [advance] [] ::
        .ifElse (.binary .or (.place ended) (.unary .not b.more)) [.assign ended (.bool true), exitRound first] [] ::
        (b.take ++ [Stmt.decl c a.elem (some (.copy (.index kept (.int 0))))])
      names := (c, a.elem) :: s.names }
    let again := againA.map (· ++ againB ++ [.expr (.method kept "clear" []), .assign ended (.bool false)])
    -- A product of three or more makes its tuple from a tuple of two.
    let (s, parts) := s.movingParts ((.transfer (.var c), a.elem) :: parts) (if makers.length > 1 then 3 else 0)
    pure ⟨s, own ++ inner.kept, a.uses ++ empty :: inner.held, again, parts⟩

/-- `product` of the iterators `makers`, whose elements have the type `tuple`.
When it `owns` the first iterable, that dies before the elements that the
product keeps, and otherwise after them. -/
def productOf (first owns : Bool) (makers : List StepMaker) (tuple : Name) : StepMaker := fun env used => do
  let p ← productSteps first makers env used
  -- All that the product holds lives as long as it does.
  let uses := p.held.map Stmt.discard
  pure { p.steps with
    take := p.steps.take ++ uses
    setup := if owns then p.kept ++ p.steps.setup else p.steps.setup ++ p.kept
    got := .call tuple (p.parts.map (·.1)), elem := .struct tuple }

/-- The statement `s` that makes the iterator of a list, where the list is one
that may change, as it is for `enumerate`: that changes all of it. -/
def changingIterator : Stmt → Stmt
  | .refDecl x (.method p "__iter__" []) => .refDecl x (.method p "$iterate" [])
  | .refDecl x (.method p "__reversed__" []) => .refDecl x (.method p "$reverse" [])
  | s => s

/-- The steps `s` of the argument `a`, of the type `t`, of a function that takes it as one that may
change (`changingIterator`). A view does not change, and neither does what an iterator walks. -/
def Steps.changing (s : Steps) (a : Expr) (t : Ty) : Steps :=
  if a matches .call .. || isView t then s else { s with setup := s.setup.map changingIterator }

end MojoGrimoire.Parse
