import MojoGrimoire.Core.Keywords
import MojoGrimoire.Parse.IteratorNames
import MojoGrimoire.Parse.IteratorSteps
import MojoGrimoire.Parse.Loops
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.WithForm

/-!
The functions of the prelude that make an iterator of others (#1825):
`enumerate`, `zip`, `map`, `filter` and `reversed`.

An iterator that a `for` loop walks is not a value here. The loop takes each
element from the lists, arrays and ranges below the calls by its own steps:
it copies the element of a list that it borrows, moves it out of one it
owns, and then moves it as many times as the iterators hand it on.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What `containerLoop` gives, also for `reversed` of a view, and of a value that
no place holds, which a variable of its own keeps. -/
def TyEnv.valueLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (b : LoopBinding := .plain) : ForLoop :=
  match source with
  | .call f [.callValue u a []] =>
    if f == reversedArgument && u matches .listIter .. then
      let (walked, u) := viewWalked b a u
      env.listLoop x (match u with | .listIter e _ => e | u => u) u walked b
        (some (.var ("$items" ++ toString env.vars.length))) (env.mutableAt prog a) (mirrored := true)
    else if f == reversedArgument then
      let kept := "$iterable" ++ toString env.vars.length
      let loop := (env.push kept u).containerLoop prog x (.method (.var kept) (reversingMethod u) []) t false b
      { loop with setup := (if isView u then .refDecl kept a else .decl kept u (some a)) :: loop.setup }
    else env.containerLoop prog x source t (env.refResult prog source) b
  | _ => env.containerLoop prog x source t (env.refResult prog source) b

/-- The steps that take an element of the iterable `e` of the type `t`,
which no iterator function gives, by those of a loop over it
(`containerLoop`). The element of an iterable that is borrowed is copied. -/
def TyEnv.leafSteps (prog : Program) (env : TyEnv) (used : List (Name × Ty)) (e : Expr) (t elem : Ty) : Steps :=
  let hidden := "$iterable" ++ toString env.vars.length
  let (setup, env, e) : List Stmt × TyEnv × Expr := match e with
    | .call f [a] =>
      if f == keptArgument || f == givenArgument then
        ([Stmt.decl hidden t (some a)], env.push hidden t,
          if f == keptArgument then .place (.var hidden) else .transfer (.var hidden))
      else ([], env, e)
    | _ => ([], env, e)
  let seen := "$seen" ++ toString (env.vars.length + used.length)
  let loop := env.valueLoop prog seen e t
  let (take, got) := match loop.next with
    | [.decl _ _ (some e)] => ([], e)
    | next => (next, .copy (.var seen))
  { setup := setup ++ loop.setup, more := loop.more, take, got, elem, env := loop.outer, names := used }

/-- The type of the elements of what a loop walks, if it is of a type that the
iterator functions take. -/
def iterated? (prog : Program) (t : Ty) : Option Ty :=
  match t with
  | .list u | .array u _ | .listIter u _ => some u
  | t => (rangeType? t).map (·.elem) <|> (iteratorElement? prog t).map (·.2) <|> collectionElem? prog t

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

/-- Whether another of the places of `args` overlaps the one at the position `k`: a function that is
given both only reads them. -/
def sharedPlace (args : List Expr) (k : Nat) : Bool :=
  match args[k]? with
  | some (.callValue _ (.place p) []) => args.zipIdx.any fun
    | (.callValue _ (.place q) [], j) => j != k && overlaps p q
    | _ => false
  | _ => false

/-- The steps that take an element out of the iterable `e` of the type `t`,
`fuel` iterators deep at most, where `used` are the names that the round has
declared already. -/
def TyEnv.steps (prog : Program) : Nat → TyEnv → List (Name × Ty) → Expr → Ty → Option Steps
  | 0, _, _, _, _ => none
  | fuel + 1, env, used, e, t => do
    let elem ← iterated? prog t
    let .call f args := e | return env.leafSteps prog used e t elem
    let some g := iteratorCallee? f | return env.leafSteps prog used e t elem
    let typed (a : Expr) : Option (Expr × Ty) := match a with
      -- An iterator that walks one of `repeat` also moves or copies the value
      -- that it holds, which shows for a type of the program.
      | .callValue u (.call f args) [] =>
        if f == iteratorCallee "repeat" && iterated? prog u matches some (.struct _) then none
        else some (.call f args, u)
      | .callValue u a [] => some (a, u)
      | _ => none
    match g, args with
    | "enumerate", [a, start] => do
      let (a, u) ← typed a
      let s := ((← env.steps prog fuel used a u).moved 1).changing a u
      let count := "$count" ++ toString s.env.vars.length
      let n := "$got" ++ toString (s.env.vars.length + 1 + s.names.length)
      pure { s with
        setup := s.setup ++ [.decl count .int (some start)]
        take := s.take ++ [.decl n .int (some (.place (.var count))),
          .assign (.var count) (.binary .add (.place (.var count)) (.int 1))]
        got := .call (tupleName [Print.tyText .int, Print.tyText s.elem]) [.place (.var n), s.got]
        elem := elem, env := s.env.push count .int, names := (n, .int) :: s.names }
    | "reversed", [r] => do
      -- The elements of a range, by their positions from the last one.
      let (r, u) ← typed r
      let range ← rangeType? u
      let .num (.int k) := range.elem | none
      guard k.signed
      let name := "$range" ++ toString env.vars.length
      let at' := "$position" ++ toString env.vars.length
      let place := Expr.place (.var at')
      let count := if range.form == .zero then .unary (.cast (.int .int)) (.place (.field (.var name) "end"))
        else .method (.var name) "__len__" []
      pure { setup := [.decl name u (some r), .decl at' .int (some count)]
             more := .binary .gt place (.int 0)
             take := [.assign (.var at') (.binary .sub place (.int 1))]
             got := .method (.var name) "__getitem__" [place]
             elem, env := (env.push name u).push at' .int, names := used }
    | "zip", a :: rest => do
      let part (env : TyEnv) (used : List (Name × Ty)) (a : Expr) : Option Steps := do
        let (a, u) ← typed a
        pure ((← env.steps prog fuel used a u).moved 3)
      let first ← part env used a
      let (all, gots) : Steps × List Expr ← rest.foldlM (init := (first, [first.got])) fun (s, gots) a => do
        let next ← part s.env s.names a
        pure ({ next with
          setup := s.setup ++ next.setup, more := s.more
          take := s.take ++ .ifElse (.unary .not next.more) [.loopExit .breakLoop] [] :: next.take },
          gots ++ [next.got])
      let .struct tuple := elem | none
      pure { all with got := .call tuple gots, elem := elem }
    | "map", [a, .callValue f fn []] => do
      let (a, u) ← typed a
      let .fn (.cons _ conv _ .nil) r _ := f | none
      let s := (← env.steps prog fuel used a u).moved 1
      let fnName := "$function" ++ toString s.env.vars.length
      let arg := if conv == .owned then s.got else match s.got with
        | .transfer p => .place p
        | e => e
      pure { s with
        setup := s.setup ++ [.decl fnName f (some fn)]
        got := .callValue f (.place (.var fnName)) [arg], elem := r, env := s.env.push fnName f }
    | "filter", [a, .callValue f fn []] => do
      -- An element that is left out starts the round again, so nothing else
      -- may have been taken in it.
      guard used.isEmpty
      let (a, u) ← typed a
      let s := (← env.steps prog fuel used a u).moved 1
      let .transfer p := s.got | none
      let fnName := "$function" ++ toString s.env.vars.length
      pure { s with
        setup := s.setup ++ [.decl fnName f (some fn)]
        take := s.take ++ [.ifElse (.callValue f (.place (.var fnName)) [.place p]) [] [.loopExit .continueLoop]]
        env := s.env.push fnName f }
    | "take", [a, n] => do
      let (a, u) ← typed a
      pure ((← env.steps prog fuel used a u).taking n)
    | "drop", [a, n] => do
      let (a, u) ← typed a
      pure ((← env.steps prog fuel used a u).dropping n used.isEmpty)
    | "take_while", [a, .callValue f fn []] => do
      let (a, u) ← typed a
      (← env.steps prog fuel used a u).takingWhile f fn used.isEmpty
    | "drop_while", [a, .callValue f fn []] => do
      guard used.isEmpty
      let (a, u) ← typed a
      (← env.steps prog fuel used a u).droppingWhile f fn
    | "count", [start, step] => pure (countingSteps env used start step)
    | "repeat", [x, n] => do
      let (x, u) ← typed x
      pure (repeatingSteps env used x n u)
    | "cycle", [a] => do
      let (a, u) ← typed a
      ((← env.steps prog fuel used a u).changing a u).cycling used.isEmpty
    | "product", args => do
      let .struct tuple := elem | none
      let makers : List StepMaker := args.zipIdx.map fun (a, k) env used => do
        let (a, u) ← typed a
        let s ← env.steps prog fuel used a u
        pure (if sharedPlace args k then s else s.changing a u)
      let owns := match args.head? >>= typed with
        | some (.place _, _) | none => false
        | some (.call g _, u) => if g == keptArgument then false else (iteratorElement? prog u).all (·.1)
        | some _ => true
      productOf used.isEmpty owns makers tuple env used
    | _, _ => none

/-- The iterables and functions that the loop over `e` starts from, `fuel`
iterators deep at most. -/
def iteratorLeaves : Nat → Expr → List Expr
  | fuel + 1, .call f args =>
    if f == reversedArgument then args.map fun | .callValue _ a [] => a | a => a else if (iteratorCallee? f).isSome then args.flatMap fun
      | .callValue _ a [] => iteratorLeaves fuel a
      | a => [a]
    else [.call f args]
  | _, e => [e]

/-- An iterator made of others outside the head of a loop is outside the
subset. -/
def outsideIterator := "an iterator that another function makes, used as a value"

/-- The construct outside the subset that a call of `f` outside the head of a
loop is, if `f` makes an iterator. -/
def iteratorOutside (f : Name) : Option String :=
  if (iteratorCallee? f).isSome || f == reversedArgument then some outsideIterator else none

/-- The places that the argument `e` of the type `t` of an iterator function
refers to, `fuel` iterators deep at most, each with its type and whether the
argument may change it. A view may, and so may what `enumerate`, `cycle`,
`product` and `reversed` make of a place (`changes`); the other functions only
read one. -/
def TyEnv.heldPlaces (env : TyEnv) (prog : Program) (changes : Bool) : Nat → Expr → Ty → List (Place × Ty × Bool)
  | fuel + 1, .call f args, _ =>
    match iteratorCallee? f with
    | some g => args.flatMap fun
      | .callValue t a [] => env.heldPlaces prog (["enumerate", "cycle", "product"].contains g) fuel a t
      | _ => []
    | none => []
  | _, .place p, t => [(p, t, changes || isView t)]
  | _, .method p _ _, _ => ((env.leafTy prog (.place p)).map (p, ·, true)).toList
  | _, _, _ => []

/-- The place that two arguments of one `zip` or `product` in `e` refer to, at
least one of which may change it, with its type; `fuel` bounds how deep `e` is
read. The compiler rejects such a call (`argumentExclusivity`). -/
def TyEnv.sharedPlace? (env : TyEnv) (prog : Program) : Nat → Expr → Option (Place × Ty)
  | fuel + 1, .call f args =>
    let inner := args.findSome? fun
      | .callValue _ a [] => env.sharedPlace? prog fuel a
      | _ => none
    if inner.isSome || !["zip", "product"].any (iteratorCallee · == f) then inner else
    let held := args.zipIdx.flatMap fun
      | (.callValue t a [], i) => (env.heldPlaces prog false 64 a t).map (i, ·)
      | _ => []
    -- `product` walks a place itself as one that may change, which only other
    -- arguments that are places may share.
    let plain (i : Nat) := args[i]?.any (· matches .callValue _ (.place _) [])
    held.findSome? fun (i, p, t, changes) =>
      let clashes (j : Nat) := changes || (f == iteratorCallee "product" && plain i && !plain j)
      -- A parameter that is a view may still change what it shows.
      let fixed := env.fixed.contains (splitPlace p).1 && !(env.readParams.contains (splitPlace p).1 && t matches .listIter _ (.view .inferred) | .listIter _ (.view .changing))
      if !fixed && held.any (fun (j, q, _) => i != j && clashes j && overlaps p q) then
        some (p, t) else none
  | _, _ => none

/-- The statement that fails when two arguments of the iterator `source` share a place
(`TyEnv.sharedPlace?`): a call that is given the place twice, or, for a parameter that a call
may not change, a declaration that stands for the error. -/
def TyEnv.clash (env : TyEnv) (prog : Program) (source : Expr) : List Stmt :=
  (env.sharedPlace? prog 64 source).toList.map fun (p, t) =>
    let x := (splitPlace p).1
    if env.fixed.contains x then .decl failedName (indexErrorType (.argumentExclusivity (.var x))) none
    else .expr (.call (functionName "swap" [Print.tyText t]) [.place p, .place p])

/-- Whether a value of the type `t` has no method `__iter__`: the name of a
type, a function, a number, a vector, `None`, or a value of a struct of the program without one
(#1597), or a file. Any other library type is left to the walks that know its methods. -/
def lacksIter (prog : Program) : Ty → Bool
  | .num _ | .bool | .noneType | .fn .. => true
  | .struct s => (typeValue? s).isSome || (Ty.struct s).lanes?.isSome ||
    (hiddenFile? s).isSome || s.all (fun c => c.isAlphanum || c == '_') && (s == "FileHandle" || !preludeTypes.contains s) &&
      (findStruct prog s).any fun sd => !sd.trait && !sd.archetype && (findMethod sd "__iter__").isNone
  | _ => false

/-- Whether a loop over `source` of the type `t` is one that the model covers,
or fails because no declaration, or more than one, takes the call. -/
def TyEnv.walkable (env : TyEnv) (prog : Program) (source : Expr) (t : Ty) : Bool :=
  (t matches .list _ | .array .. | .listIter ..) || (rangeType? t).isSome || lacksIter prog t || source matches .funRef _ ||
    (env.steps prog 64 [] source t).isSome || match source with
    | .call f _ => f.startsWith unmetMark ||
      let imported := iterationFunctions.filter prog.imported.contains
      let plain := (givenNames f).2
      (iteratorFunctions ++ imported ++ ["reversed"]).contains (markedBaseName f) ||
        (if imported.contains plain then plain == "count" || plain == "repeat"
         else iterationFunctions.contains plain && !prog.funs.any (·.name == plain))
    | _ => false

/-- Whether a loop with the binding `b` over the iterable `source`, of
type `t`, is one the model covers (#1594): `for var` and `for ref` over a
range, `for var` over a list, and `for ref` over a list the loop borrows,
a place or a reference result. -/
def TyEnv.coveredBinding (env : TyEnv) (prog : Program) (b : LoopBinding) (source : Expr)
    (t : Ty) : Bool :=
  b == .plain || (rangeType? t).isSome || t matches .list _ | .array .. | .listIter _ (.view _) &&
    (b == .var || isView t || source matches .place _ || env.refResult prog source)

/-- Whether `e`, or what an iterator function in it is given, is a call that no declaration takes:
its error comes before any of the loop. `fuel` bounds how deep it nests. -/
def failsFirst : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, .call f args =>
    isAmbiguousName f || isNoMatchName f || f.startsWith unmetMark || iteratorFunctions.contains f && args.any (failsFirst fuel)
  | _, _ => false

/-- Whether a loop over `source` of the type `t` may bind its names as `b`
says: those over an iterator that another makes own what they get. A `for ref`
over `reversed` of a list changes the list, and one over `reversed` of a range
binds a number of its own. -/
def TyEnv.bindable (env : TyEnv) (prog : Program) (b : LoopBinding) (source : Expr) (t : Ty) : Bool :=
  let wrong := failsFirst 64 source
  if wrong || lacksIter prog t || (iteratorElement? prog t).isNone && env.coveredBinding prog b source t then true else match iteratorElement? prog t, source with
    | some (_, u), .call f _ => b == .plain && !(u matches .list _ | .listIter ..) || b != .plain || f == iteratorCallee "reversed"
    | _, .method _ m [] => ["__reversed__", "$reverse"].contains m
    | _, .call f [.callValue u _ []] => f == reversedArgument && u matches .listIter .. || b == .var
    | _, _ => b == .var && t matches .listIter ..

/-- The statements that give the element `e` of the type `t`, which the loop
made, to the name `x`, as `b` says, by way of the variable `h`. A plain name
takes it as it is, and may not change; `ref` names a value that nothing else holds. -/
def namedElement (h : Name) (b : LoopBinding) (x : Name) (t : Ty) (e : Expr) : List Stmt :=
  if b == .plain && !x.startsWith (unusedName "") && x != "_" then
    [.decl h t (some e),
      .decl x t (some (.method (.transferred (.var h)) "$takeFirst" []))]
  else ownElement h (if b == .ref then .var else b) x t e

/-- The loop `loop`, whose plain name `x` no assignment changes when it stands
for a view or for a value that a text was cut into (#1820). -/
def ForLoop.plain (loop : ForLoop) (h x : Name) : ForLoop :=
  match loop.next with
  | [.decl y t (some e@(.method _ "$element" _))] => { loop with next := namedElement h .plain y t e }
  | _ =>
    if (loop.inner.lookup x).any isView then { loop with inner := { loop.inner with loopViews := x :: loop.inner.loopViews } }
    else loop

/-- What a `for` does before each round and to find its next element, as
`containerLoop` says, also over an iterator that another makes: the loop then
owns what each round takes. Before one over a place that two arguments share
(`TyEnv.clash`) stands what no program may do either, and
before one over a value with no `__iter__` the call of that method. -/
def TyEnv.anyLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (b : LoopBinding := .plain) : ForLoop :=
  if lacksIter prog t || source matches .funRef _ then
    let loop := env.valueLoop prog x source t b
    { loop with setup := [.expr (.call (missingIter (Print.tyText t)) [source])] }
  else match (iteratorElement? prog t).bind fun _ => env.steps prog 64 [] source t with
  | none =>
    let loop := env.valueLoop prog x source t b
    if b == .plain && x != "_" then loop.plain env.elementName x else loop
  | some s =>
    let inner := s.names.reverse.foldl (init := s.env) fun env (y, u) => env.push y u
    ⟨env.clash prog source ++ s.setup, s.more, s.take ++ namedElement s.env.elementName b x s.elem s.got,
      if b == .plain then { inner.push x s.elem with fixed := x :: inner.fixed } else inner.push x s.elem, s.env⟩

/-- What a `for` does, as `anyLoop` says. An element for a name that only a
part of the body uses that may not run (`lateName`) is made first and then
moved into its variable, as one that nothing uses is. -/
def TyEnv.forLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (b : LoopBinding := .plain) : ForLoop :=
  if x.startsWith (lateName "") then
    let y := (x.drop (lateName "").length).toString
    (env.anyLoop prog (unusedName y) source t b).renamed (unusedName y) y
  else env.anyLoop prog x source t b

end MojoGrimoire.Parse
