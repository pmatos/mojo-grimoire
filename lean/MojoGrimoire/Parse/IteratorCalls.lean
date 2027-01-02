import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.Iterators
import MojoGrimoire.Parse.Binary

/-!
Which version of a function that makes an iterator a call runs (#1825).

`enumerate`, `zip`, `map`, `filter` and most functions of `std.itertools` have
a version that reads what they
walk and one that owns it. The call takes the cheaper one: a place given to
the version that owns costs 2, and an owned value given to the one that reads
costs 1.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the two versions of an iterator function cost for one argument: the
version that reads it, and the one that owns it. One that cannot take it has
no cost. -/
structure IterableCost where
  reads : Option Nat
  owns : Option Nat

/-- Whether the inferred `e` of the type `t` walks a range from its end. -/
def backwardRange (e : Expr) (t : Ty) : Bool :=
  t matches .struct _ && (typeName t).startsWith "_ReversedRange[" || match e with
    | .call f [.callValue u _ []] => f == iteratorCallee "reversed" && (rangeType? u).isSome
    | _ => false

/-- The costs of the inferred argument `e` of the type `t`. A range, forwards or
backwards, is only read, as is any iterator that an assignment copies. An iterator that owns what it walks
is only owned. -/
def TyEnv.iterableCost (prog : Program) (env : TyEnv) (e : Expr) (t : Ty) : IterableCost :=
  if (rangeType? t).isSome || backwardRange e t then ⟨some 0, none⟩ else
  if isIteratorTy t && copyingOf prog t == .implicit || t matches .listIter _ .forward | .listIter _ .backward then ⟨some 0, none⟩ else
  match iteratorElement? prog t with
  | some (owns, _) =>
    -- What `take_items` gives is only `Iterable`.
    if genericOf? (typeName t) == some "_TakeEntryIter" then ⟨some (if e matches .place _ then 0 else 1), none⟩ else
    if owns then ⟨none, some 0⟩ else if isIteratorTy t && e matches .place _ then ⟨some 0, some 2⟩ else ⟨some 1, some 0⟩
  | none =>
    -- A slice is a value, which refers to the elements.
    let (reads, owns) := if env.inPlace prog e t && !(t matches .listIter _ (.view _) && !(e matches .place _)) then (0, 2) else (1, 0)
    ⟨some reads, if (programIterable? prog t).isSome then none else some owns⟩

/-- The sum of the costs `cs`, if each argument has one. -/
def costSum (cs : List (Option Nat)) : Option Nat := cs.foldlM (fun n c => c.map (n + ·)) 0

/-- Whether the version that owns takes the iterables `rs`, and none when the
two versions cost the same or neither takes them. A version is not there for
a range that is owned. -/
def TyEnv.iterablesOwned (prog : Program) (env : TyEnv) (rs : List (Expr × Ty)) : Option Bool :=
  let cs := rs.map fun (e, t) => env.iterableCost prog e t
  match costSum (cs.map (·.reads)), costSum (cs.map (·.owns)) with
  | some r, some o => if r == o then none else some (o < r)
  | some _, none => some false
  | none, some _ => some true
  | none, none => none

/-- Whether the version of `product` that owns takes the inferred iterables `rs`,
if one does. It walks all but the first again, for which it copies them. No list,
and no iterator that owns elements, is copied so. -/
def TyEnv.productOwned (prog : Program) (env : TyEnv) (rs : List (Expr × Ty)) : Option Bool :=
  let costs := rs.map fun (e, t) => env.iterableCost prog e t
  let again := rs.tail.all fun (_, t) => (iteratorElement? prog t).any (!·.1) || isOptionalTy t && copyingOf prog t != .none
  match costSum (costs.map (·.reads)), if again then costSum (costs.map (·.owns)) else none with
  | some r, some o => some (o < r)
  | some _, none => some false
  | none, some _ => some true
  | none, none => none

/-- The argument `e` of the type `t` as the version that `owns` or reads
takes it. -/
def TyEnv.iterableFor (prog : Program) (env : TyEnv) (owns : Bool) (e : Expr) (t : Ty) : Expr :=
  let place := env.inPlace prog e t
  let plain := (rangeType? t).isSome || (iteratorElement? prog t).isSome || t matches .listIter ..
  typedArgument t (if plain || place != owns then e else if owns then .call givenArgument [e] else match borrowedTransfer e with
    | .place p => .place p
    | e => .call keptArgument [e])

/-- Whether an iterator over `e` of the type `t` owns elements: those of a
value, or of an iterator that owns them. An iterator that reads its elements
does not, whichever version takes it. -/
def TyEnv.ownsIterable (prog : Program) (env : TyEnv) : Expr × Ty → Bool
  | (e, t) => match iteratorElement? prog t with
    | some (owns, _) => owns
    | none => !((rangeType? t).isSome || t matches .listIter .. || isView t || env.inPlace prog e t)

/-- The type of the elements of the deques or linked lists of the type `t`, if
the program declares it. -/
def sequenceType? (prog : Program) (t : Ty) : Option Ty := do
  guard (isSequenceTy t)
  let .list u ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  pure u

/-- The argument `r` of an iterator function, or, for the place of a deque or a
linked list, the list that holds its elements (#2061). -/
def walkedEntries (prog : Program) (r : Expr × Option Ty) : Expr × Option Ty :=
  match r.1, r.2.bind (sequenceType? prog) with
  | .place p, some u => (.place (.field p entriesField), some (.list u))
  | _, _ => r

/-- The arguments `es` of a call that is an error, but for the iterators that the head of a loop makes
without a value (`iteratorCallee`): nothing asks them for an element. -/
def unmadeIterators (es : List Expr) : List Expr :=
  es.filter fun
    | .call g _ => (iteratorCallee? g).isNone && g != reversedArgument
    | _ => true

/-- The call of the iterator function `f`, or of `reversed`, on the inferred
arguments `rs`, when a declaration takes them; `count` gives the number that
`enumerate` starts with, if it is one. -/
def TyEnv.iteratorCall (prog : Program) (env : TyEnv) (f : Name) (rs : List (Expr × Option Ty))
    (count : Expr × Option Ty → Option Expr) : Option (Expr × Option Ty) := do
  let made (iterables : List (Expr × Ty)) (more : List Expr) (elem : List Ty → Ty) : Option (Expr × Option Ty) := do
    let elems ← iterables.mapM fun (_, t) => iterated? prog t
    let costs := iterables.map fun (e, t) => env.iterableCost prog e t
    guard ((costSum (costs.map (·.reads))).isSome || (costSum (costs.map (·.owns))).isSome)
    let some owns := env.iterablesOwned prog iterables | return (.call (ambiguousName f) (unmadeIterators (rs.map (·.1))), none)
    pure (.call (iteratorCallee f) ((iterables.map fun (e, t) => env.iterableFor prog owns e t) ++ more),
      some (iteratorTy (owns && iterables.any (TyEnv.ownsIterable prog env)) (elem elems)))
  let typed (r : Expr × Option Ty) : Option (Expr × Ty) := do pure (r.1, ← r.2)
  -- Over an iterator that is outside the subset, this one is too.
  if rs.any (fun (e, t) => t.isNone && match e with
      | .call g _ => prog.imported.contains g && iterationFunctions.contains g && (unfitSig g).isNone
      | _ => false) then return (.call f (rs.map (·.1)), none)
  -- A text is walked by its characters in a loop alone.
  if (iteratorFunctions ++ iterationFunctions).contains f && !["repeat", "count"].contains f && rs.any (fun r => textTy r.2) then
    return (.call (noMatchName f) (rs.map (borrowedTransfer ·.1)), none)
  -- What these call reads each element; that of `map` may own it.
  let calledWith (t : Ty) : List Conv := match t with
    | .fn ps _ _ => ps.toList.map (·.2.1)
    | _ => []
  if ["map", "filter", "take_while", "drop_while"].contains f && (rs[1]?.bind (·.2)).any fun t =>
      (calledWith t).any fun c => c != .read && !(f == "map" && c == .owned) then
    return (.call (noMatchName f) (rs.map (borrowedTransfer ·.1)), none)
  match f, rs with
  | "enumerate", r :: rest => do
    let start ← match rest with
      | [] => some (.int 0)
      | [(e, t)] => match splitKeyword e with
        | (some "start", e) =>
          if t.any fun t => (count (e, some t)).isNone then return (.call (noMatchName f) [r.1, e], none)
          count (e, t)
        | _ => none
      | _ => none
    made [← typed r] [start] fun ts => .struct (tupleName (Print.tyText .int :: ts.map Print.tyText))
  | "zip", [] => some (.call (ambiguousName f) [], none)
  | "zip", _ :: _ => do made (← rs.mapM typed) [] fun ts => .struct (tupleName (ts.map Print.tyText))
  | "map", [r, (g, some h)] => do
    let (c, u, v) ← mapperOf? prog h
    guard (c == .read || c == .owned)
    let r ← typed r
    guard (iterated? prog r.2 == some u && !isView u)
    made [r] [typedArgument h g] fun _ => v
  | "filter", [r, (g, some h)] => do
    let .fn (.cons _ _ u .nil) .bool false := h | none
    let r ← typed r
    guard (iterated? prog r.2 == some u && !isView u)
    made [r] [typedArgument h g] fun _ => u
  | "take", [r, n] | "drop", [r, n] => do
    let n ← count n
    let r ← typed r
    made [r] [n] fun ts => ts.headD .unknown
  | "take_while", [r, (g, some h)] | "drop_while", [r, (g, some h)] => do
    let .fn (.cons _ _ u .nil) .bool false := h | none
    let r ← typed r
    guard (iterated? prog r.2 == some u)
    made [r] [typedArgument h g] fun _ => u
  | "cycle", [r] => do
    let r ← typed r
    let u ← iterated? prog r.2
    let .call c [.callValue t a []] := (← made [r] [] fun _ => u).1 | none
    let a := match a with
      | .call g [e] => if g == keptArgument || g == givenArgument then e else a
      | _ => a
    let owned := env.ownsIterable prog r
    guard (!owned || (iteratorElement? prog t).isNone && copyingOf prog u != .none)
    pure (.call c [if owned then typedArgument t (.call keptArgument [a]) else .callValue t a []],
      some (iteratorTy false u))
  | "count", [start, step] => do
    pure (.call (iteratorCallee f) [← count start, ← count step], some (iteratorTy false .int))
  | "repeat", [r, n] => do
    let n ← count n
    let (e, t) ← typed r
    let t ← materialized e t
    guard (copyingOf prog t != .none)
    pure (.call (iteratorCallee f) [typedArgument t e, n], some (iteratorTy false t))
  | "product", rs => do
    guard (2 ≤ rs.length && rs.length ≤ 4)
    let rs ← rs.mapM typed
    let elems ← rs.mapM fun (_, t) => iterated? prog t
    let owns ← env.productOwned prog rs
    -- An element is copied from a list that is only read, also from one that
    -- no place holds. It borrows a transfer.
    let given := rs.map fun (e, t) => if owns then env.iterableFor prog true e t else typedArgument t
      (if env.ownsIterable prog (e, t) && (iteratorElement? prog t).isNone then
        match borrowedTransfer e with | .place p => .place p | e => .call keptArgument [e] else e)
    pure (.call (iteratorCallee f) given, some (iteratorTy false (.struct (tupleName (elems.map Print.tyText)))))
  | "reversed", [(e, some t)] =>
    let twice := match e with
      | .call g [.callValue u _ []] => g == iteratorCallee f && (rangeType? u).isSome
      | _ => backwardRange e t
    if twice then return (.call (unmetMark ++ f) (unmadeIterators [borrowedTransfer e]), none)
    if let some r := rangeType? t then
      -- Only one with a step goes backwards when its elements have no sign.
      if r.form != .strided && (match r.elem with | .num (.int k) => !k.signed | _ => false) then return (.call (unmetMark ++ f) [e], none)
      return (.call (iteratorCallee f) [typedArgument t e], some (iteratorTy false r.elem))
    let entries := (reversedWalk? e t).bind fun _ => iteratorElem? prog t
    if let some u := entries <|> if isDictTy t || isDequeTy t then collectionElem? prog t else none then
      return (.call (iteratorCallee f) [typedArgument t e], some (iteratorTy false u))
    let u ← match t with
      | .list u | .array u _ => some u
      | .listIter u (.view _) => if isTextSpan t then none else some u
      | _ => none
    if (untypedList e).isSome then return (.call (ambiguousName f) [e], none)
    guard (copyingOf prog u != .none)
    if t matches .listIter .. then
      return (.call reversedArgument [typedArgument t (borrowedTransfer e)], some (.listIter u .backward))
    match borrowedTransfer e with
    | .place p => pure (.method p (reversingMethod t) [], some (.listIter u .backward))
    | e => pure (.call reversedArgument [typedArgument t e], some (.listIter u .backward))
  | _, _ => none

end MojoGrimoire.Parse
