import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.Iterators
import MojoGrimoire.Parse.Binary

/-!
Which version of a function that makes an iterator a call runs (#1825).

`enumerate`, `zip`, `map` and `filter` have a version that reads what they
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

/-- The costs of the inferred argument `e` of the type `t`. A range is only
read, and an iterator that owns what it walks is only owned. -/
def TyEnv.iterableCost (prog : Program) (env : TyEnv) (e : Expr) (t : Ty) : IterableCost :=
  if (rangeType? t).isSome then ⟨some 0, none⟩ else
  match iteratorElement? prog t with
  | some (owns, _) => ⟨if owns then none else some 1, some 0⟩
  | none => if e matches .place _ || env.refResult prog e then ⟨some 0, some 2⟩ else ⟨some 1, some 0⟩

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

/-- The argument `e` of the type `t` as the version that `owns` or reads
takes it. -/
def TyEnv.iterableFor (prog : Program) (env : TyEnv) (owns : Bool) (e : Expr) (t : Ty) : Expr :=
  let place := e matches .place _ || env.refResult prog e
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
    | none => !((rangeType? t).isSome || t matches .listIter .. || isView t || e matches .place _ || env.refResult prog e)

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

/-- The call of the iterator function `f`, or of `reversed`, on the inferred
arguments `rs`, when a declaration takes them; `count` gives the number that
`enumerate` starts with, if it is one. -/
def TyEnv.iteratorCall (prog : Program) (env : TyEnv) (f : Name) (rs : List (Expr × Option Ty))
    (count : Expr × Option Ty → Option Expr) : Option (Expr × Option Ty) := do
  let made (iterables : List (Expr × Ty)) (more : List Expr) (elem : List Ty → Ty) : Option (Expr × Option Ty) := do
    let elems ← iterables.mapM fun (_, t) => iterated? prog t
    let some owns := env.iterablesOwned prog iterables | return (.call (ambiguousName f) (rs.map (·.1)), none)
    pure (.call (iteratorCallee f) ((iterables.map fun (e, t) => env.iterableFor prog owns e t) ++ more),
      some (iteratorTy (owns && iterables.any (TyEnv.ownsIterable prog env)) (elem elems)))
  let typed (r : Expr × Option Ty) : Option (Expr × Ty) := do pure (r.1, ← r.2)
  match f, rs with
  | "enumerate", r :: rest => do
    let start ← match rest with
      | [] => some (.int 0)
      | [(e, t)] => match splitKeyword e with
        | (some "start", e) => count (e, t)
        | _ => none
      | _ => none
    made [← typed r] [start] fun ts => .struct (tupleName (Print.tyText .int :: ts.map Print.tyText))
  | "zip", [] => some (.call (ambiguousName f) [], none)
  | "zip", _ :: _ => do made (← rs.mapM typed) [] fun ts => .struct (tupleName (ts.map Print.tyText))
  | "map", [r, (g, some h)] => do
    let .fn (.cons _ _ u .nil) v false := h | none
    let r ← typed r
    guard (iterated? prog r.2 == some u)
    made [r] [typedArgument h g] fun _ => v
  | "filter", [r, (g, some h)] => do
    let .fn (.cons _ _ u .nil) .bool false := h | none
    let r ← typed r
    guard (iterated? prog r.2 == some u)
    made [r] [typedArgument h g] fun _ => u
  | "reversed", [(e, some t)] =>
    if let some r := rangeType? t then
      -- A range of an unsigned type, or of floating-point numbers, is outside.
      let covered := match r.elem with
        | .num (.int k) => k.signed
        | _ => false
      return if covered then (.call (iteratorCallee f) [typedArgument t e], some (iteratorTy false r.elem))
        else (.call f [e], none)
    let u ← match t with
      | .list u | .array u _ => some u
      | .listIter u (.view _) => if isTextSpan t then none else some u
      | _ => none
    if (untypedList e).isSome then return (.call (ambiguousName f) [e], none)
    guard (copyingOf prog u != .none)
    if isView t then
      return (.call reversedArgument [typedArgument t (borrowedTransfer e)], some (.listIter u .backward))
    match borrowedTransfer e with
    | .place p => pure (.method p (reversingMethod t) [], some (.listIter u .backward))
    | e => pure (.call reversedArgument [typedArgument t e], some (.listIter u .backward))
  | _, _ => none

end MojoGrimoire.Parse
