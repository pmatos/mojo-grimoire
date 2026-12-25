import MojoGrimoire.Parse.IteratorCalls

/-!
What a call that makes an iterator gives outside the head of a loop (#1825): a
value of one of the types of `MojoGrimoire.Parse.iteratorDecl`.

`MojoGrimoire.Parse.TyEnv.iteratorCall` says which version of the function runs
and how each argument is passed. The value holds an iterator over each: over a
place a pointer to it, over a value the elements themselves, and a copy of an
iterator that a variable holds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The iterator of the kind `g` that holds a pointer to what `e` gives, a place
or a value that a hidden variable then holds. It only reads the elements when
`reads` holds. -/
def TyEnv.pointingIterator (prog : Program) (env : TyEnv) (g : Name) (reads : Bool) (e : Expr) : Option (Expr × Ty) := do
  let made := pointerMade e
  let made := if reads || !(e matches .place _) then .list (.listIter .unknown (.pointer .reading .open)) [made] else made
  let (made, t) := env.settle prog (made, some (.listIter .unknown (.pointer .inferred .open)))
  let t := iteratorOf g [← t]
  pure (construction t [made], t)

/-- The iterator over the argument `a` of the type `t` that an iterator function
takes, with its type. The version of the function that `taken` says owns it asks an iterator
that no variable holds for itself, and the other one for a copy. -/
def TyEnv.iteratorOver (prog : Program) (env : TyEnv) (reads : Bool) (t : Ty) (a : Expr) (taken := false) : Option (Expr × Ty) := do
  if (rangeType? t).isSome || isIteratorTy t && copyingOf prog t == .implicit then return (a, t)
  if isIteratorTy t then
    let p := match a with
      | .place p => p
      | .transfer p => .transferred p
      | a => .deref "$refIterator" a
    return (if a matches .place _ then .copy p else .method p (if taken then "$into" else "copy") [], t)
  if let .listIter _ (.view _) := t then
    let (e, u) := env.heldElement prog (a, some t)
    let u := iteratorOf "_ListIter" [← u]
    return (construction u [e], u)
  if let (.method p m [], .listIter _ .backward) := (a, t) then
    guard (["__reversed__", "$reverse"].contains m)
    return ← env.pointingIterator prog "_ReversedIter" reads (.place p)
  -- Whether the iterator owns what it walks: the call says so, or no place holds it.
  let place := a matches .place _ || env.refResult prog a
  let (owns, e) := match a with
    | .call f [e] => if f == keptArgument then (false, e) else if f == givenArgument then (true, e) else (!place, a)
    | _ => (!place, a)
  let e := if e matches .list .unknown _ then (env.retype prog t e).1 else e
  let holding (g : Name) (t : Ty) (e : Expr) : Option (Expr × Ty) :=
    let u := iteratorOf g [t]
    some (construction u [e], u)
  match t with
  | .list _ => if owns then holding "_OwnedIter" t e else env.pointingIterator prog "_ListIter" reads e
  | .array u _ =>
    if !owns then env.pointingIterator prog "_ListIter" reads e
    -- The list of the elements of an array of plain values.
    else if let .list .unknown _ := a then holding "_OwnedIter" (.list u) (env.retype prog (.list u) a).1
    else if u matches .num _ | .bool | .string then holding "_OwnedIter" (.list u) (.listInit u [e])
    else none
  | _ =>
    if (collectionEntry? prog t).isSome then
      if owns then holding "_OwnedKeyIter" t e else env.pointingIterator prog "_KeyIter" reads e
    else if isOptionalTy t then
      if owns then holding "_OwnedOptionalIter" t (match e with | .place p => .transfer p | e => e)
      else holding "_OptionalIter" t e
    else do
      let fd ← programIterable? prog t
      let p := match e with
        | .place p => p
        | .transfer p => .transferred p
        | e => .deref "$refIterable" e
      pure (.method p fd.name [], fd.result)

/-- The kind of iterator that the function `f` makes. -/
def iteratorKinds : List (Name × Name) :=
  [("enumerate", "_Enumerate"), ("zip", "_ZipIterator"), ("map", "_MapIterator"), ("filter", "_FilterIterator"),
   ("take", "_TakeIterator"), ("drop", "_DropIterator"), ("take_while", "_TakeWhileIterator"),
   ("drop_while", "_DropWhileIterator"), ("cycle", "_CycleIterator"), ("count", "_CountIterator"),
   ("repeat", "_RepeatIterator"), ("product", "_ProductIterator")]

/-- The value that the inferred call `r` of an iterator function
(`TyEnv.iteratorCall`) gives, if it is one that the model has. -/
def TyEnv.iteratorValue (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Expr × Option Ty :=
  let typed (r : Expr × Ty) : Expr × Option Ty := (r.1, some r.2)
  let value : Option (Expr × Ty) := do
    let over (reads : Bool) (a : Expr) (taken := true) : Option (Expr × Ty) := match a with
      | .callValue t a [] => env.iteratorOver prog reads t a taken
      | _ => none
    let iterables (args : List Expr) : List (Expr × Ty) := args.filterMap fun
      | .callValue t a [] => some (match a with
        | .call f [e] => if f == keptArgument then e else if f == givenArgument then .transfer (.var "$given") else a
        | a => a, t)
      | _ => none
    match r.1 with
    | .method p m [] =>
      let u ← r.2
      guard (u matches .listIter _ .backward | .listIter _ .forward)
      if m == "__iter__" || m == "$iterate" then env.pointingIterator prog "_ListIter" false (.place p)
      else env.iteratorOver prog false u r.1
    | .call f args =>
      if f == reversedArgument then
        let [.callValue t a []] := args | none
        if t matches .listIter .. then
          let (e, u) := env.heldElement prog (a, some t)
          let u := iteratorOf "_ReversedIter" [← u]
          return (construction u [e], u)
        return ← env.pointingIterator prog "_ReversedIter" false a
      if let (true, [.callValue t a []]) := (f == iteratorCallee "reversed", args) then
        if let some r := rangeType? t then return ← reversedRange r a
        if let (some u, .list _ made) := (reversedWalk? a t, a) then return (.list u (made.map fun
          | .call _ es => .call (typeName u) es
          | e => e), u)
        return ← env.pointingIterator prog "_ReversedKeyIter" false a
      let f ← iteratorCallee? f
      let g ← iteratorKinds.lookup f
      let make (is : List (Expr × Ty)) (more : List (Expr × Ty)) (last : List Expr) : Expr × Ty :=
        let t := iteratorOf g ((is ++ more).map (·.2))
        (construction t ((is ++ more).map (·.1) ++ last), t)
      match f, args with
      | "zip", args => return make (← args.mapM (over true · ((env.iterablesOwned prog (iterables args)).getD true))) [] []
      | "product", args => do
        let taken := (env.productOwned prog (iterables args)).getD true
        let places := args.zipIdx.filterMap fun
          | (.callValue _ (.place p) [], k) => some (p, k)
          | _ => none
        -- Two arguments that are the same place only read it.
        let shared (k : Nat) := places.any fun (p, i) => i == k && places.any fun (q, j) => j != k && overlaps p q
        let is ← args.zipIdx.mapM fun (a, k) => over (shared k) a taken
        -- That of the last two, then of the one before them and that, and so on.
        let last :: before := is.reverse | none
        let all := before.zipIdx.foldl (init := last) fun all (i, k) =>
          let pair := make [i, all] [] []
          let t := iteratorOf "_FlatIterator" [pair.2]
          if k == 0 then pair else (construction t [pair.1], t)
        return all
      | "map", [a, .callValue h fn []] | "filter", [a, .callValue h fn []] | "take_while", [a, .callValue h fn []]
      | "drop_while", [a, .callValue h fn []] => return make [← over true a] [(fn, h)] []
      | "enumerate", [a, n] => return make [← over false a] [] [n]
      | "take", [a, n] | "drop", [a, n] => return make [← over true a] [] [n]
      | "cycle", [a] => return make [← over false a] [] []
      | "count", [n, step] => return make [] [] [n, step]
      | "repeat", [.callValue t e [], n] =>  return make [] [(borrowedTransfer e, t)] [n]
      | _, _ => none
    | _ => none
  value.elim r typed
where
  /-- The iterator that gives the elements of the range `e` from the last one: of
  a call of `range` or of a range that a place holds. -/
  reversedRange (r : RangeType) (e : Expr) : Option (Expr × Ty) := do
    let one := Expr.unary (.cast (match r.elem with | .num n => n | _ => .int .int)) (.int 1)
    let zero := Expr.unary (.cast (match r.elem with | .num n => n | _ => .int .int)) (.int 0)
    let bounds ← match e, r.form with
      | .call "range" [n], _ => some [zero, n, one]
      | .call "range" [a, b], _ => some [a, b, one]
      | .call "range" bs, _ => some bs
      | .place p, .zero => some [.place (.field p "curr"), .place (.field p "end"), one]
      | .place p, .sequential => some [.place (.field p "start"), .place (.field p "end"), one]
      | .place p, .strided => some [.place (.field p "start"), .place (.field p "end"), .place (.field p "step")]
      | _, _ => none
    let u := iteratorOf "_ReversedRange" [r.elem]
    pure (construction u bounds, u)

/-- The methods of a dictionary that make an iterator over it, with its kind. -/
def entriesMethods : List (Name × Name) := [("keys", "_KeyIter"), ("values", "_ValueIter"), ("items", "_EntryIter")]

/-- Whether `t` walks a range of floating-point numbers from its end, which does not
say how many are left. -/
def unboundedRange (prog : Program) (t : Ty) : Bool :=
  backwardRange (.place (.var "")) t && (iteratorElem? prog t).any fun
    | .num (.int _) => false
    | _ => true

/-- The iterator that the method `m` of the place `p` of the type `t` gives: over a
dictionary for `keys`, `values` and `items`, and over a range from its end for `__reversed__`. -/
def TyEnv.entriesCall? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  let t ← t
  if m == "bounds" && unboundedRange prog t then return (.call (unmetMark ++ m) [.place p], none)
  if m == "__reversed__" && ((rangeType? t).isSome || backwardRange (.place p) t) && args.get.isEmpty then
    let e := match p with | .deref _ e => e | p => .place p
    return env.iteratorValue prog (← env.iteratorCall prog "reversed" [(e, some t)] fun _ => none)
  let g ← entriesMethods.lookup m
  guard ((isDictTy t || isCounterTy t) && args.get.isEmpty)
  let (e, u) ← env.pointingIterator prog g (!env.freePlace prog p) (.place p)
  pure (e, some u)

/-- The receiver of a method that takes the iterator `e`, or a copy of one that a
variable keeps. -/
def walkedPlace : Expr → Place
  | .place p => .deref "$refWalk" (.copy p)
  | .transfer p => .transferred p
  | e => .deref "$refWalk" e

/-- The callee of the call that a loop over an optional value makes of `iter`,
which no program can write. -/
def iterCall : Name := "$iter"

/-- The call `iter(x)` of the prelude on the inferred `x`, a list, an array or a
view, and `List(x)`, `any(x)` and `all(x)` of an iterator that a variable holds. -/
def TyEnv.iterValue? (prog : Program) (env : TyEnv) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  if f == iterCall then
    let [(e, some t)] := args.get | none
    return ← (env.iteratorOver prog false t e).map fun (e, t) => (e, some t)
  if f == "any" || f == "all" then
    guard (builtinName prog f)
    let [(e, some t)] := args.get | none
    guard (isIteratorTy t && iteratorElem? prog t == some .bool)
    let p := match e with
      | .place p => if copyingOf prog t == .none then p else walkedPlace e
      | e => walkedPlace e
    return (.method p ("$" ++ f) [], some .bool)
  guard ((f == "iter" || f == "List" || f.startsWith "List[") && (builtinName prog f || (f.startsWith "List" && (findStruct prog "List").isNone && (findFun prog "List").isNone)))
  let [(e, some t)] := args.get | none
  if f == "iter" then
    guard (t matches .list _ | .array .. | .listIter _ (.view _) || (collectionEntry? prog t).isSome || isOptionalTy t)
    let (e, t) ← env.iteratorOver prog false t e
    return (e, some t)
  guard (isIteratorTy t)
  let u ← iteratorElem? prog t
  guard (f == "List" || appliedName "List" [Print.tyText u] == f)
  -- One that cannot be copied is no iterable that a list is made of.
  if copyingOf prog t == .none then return (.call (noMatchName "List") [borrowedTransfer e], none)
  if unboundedRange prog t then return (.call (unmetMark ++ "List") [borrowedTransfer e], none)
  let p := match e with
    | .place p => p
    | .transfer p => .transferred p
    | e => .deref "$refWalk" e
  pure (.method p "$listed" [], some (.list u))

/-- The list `List[u](x)` of the inferred arguments `rs`. An iterator that a
variable could hold is walked for it (#1825). -/
def TyEnv.listMade (prog : Program) (env : TyEnv) (u : Ty) (rs : List (Expr × Option Ty)) : Expr × Option Ty :=
  let walked : Option (Expr × Option Ty) := do
    let [(_, some t)] := rs | none
    guard (isIteratorTy t)
    env.iterValue? prog (appliedName "List" [Print.tyText u]) rs
  walked.getD
    (.listInit u (env.listSource prog (some u) (rs.map fun r => listed prog (iterPieces true r))), some (.list u))

end MojoGrimoire.Parse
