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

/-- A pointer to what `e` gives, a place or a value that a hidden variable then holds, with
its type. It only reads when `reads` holds. -/
def TyEnv.pointerTo (prog : Program) (env : TyEnv) (reads : Bool) (e : Expr) : Option (Expr × Ty) := do
  let made := pointerMade e (reads || !(e matches .place _))
  let (made, t) := env.settle prog (made, some (.listIter .unknown (.pointer .inferred .open)))
  return (made, ← t)

/-- The iterator `r` over elements of the type `u`, or the call of `iter` that fails for a
type whose values cannot be copied: a list, an array and a view ask that of their elements
where the program has the type. Generic code need not know it. -/
def copyableOnly (prog : Program) (u : Ty) (r : Expr × Ty) : Expr × Ty :=
  let isOpen := match u with
    | .struct a => (findStruct prog a).any (·.archetype)
    | _ => false
  if u == .unknown || isOpen || copyingOf prog u != .none then r else (.call (unmetCallee false "iter") [r.1], r.2)

/-- The iterator of the kind `g` that holds a pointer to what `e` gives (`TyEnv.pointerTo`). -/
def TyEnv.pointingIterator (prog : Program) (env : TyEnv) (g : Name) (reads : Bool) (e : Expr) : Option (Expr × Ty) := do
  let (made, t) ← env.pointerTo prog reads e
  let t := iteratorOf g [t]
  let r := (construction t [made], t)
  pure (if g == "_ListIter" then copyableOnly prog ((iteratorElem? prog t).getD .unknown) r else r)

/-- The iterator over the argument `a` of the type `t` that an iterator function
takes, with its type. The version of the function that `taken` says owns it asks an iterator
that no variable holds for itself, and the other one for a copy. The owning version also takes
one that a variable holds, which then has to be implicitly copyable. -/
def TyEnv.iteratorOver (prog : Program) (env : TyEnv) (reads : Bool) (t : Ty) (a : Expr) (taken := false) : Option (Expr × Ty) := do
  if (rangeType? t).isSome || isIteratorTy t && copyingOf prog t == .implicit then return (a, t)
  if isIteratorTy t then
    let p := match a with
      | .place p => p
      | .transfer p => .transferred p
      | a => .deref "$refIterator" a
    return (if a matches .place _ then (if taken then a else .copy p) else .method p (if taken then "$into" else "copy") [], t)
  if let .listIter elem (.view _) := t then
    let (e, u) := env.heldElement prog (a, some t)
    let u := iteratorOf "_ListIter" [← u]
    return copyableOnly prog (if isTextSpan t then .unknown else elem) (construction u [e], u)
  if let (.method p m [], .listIter _ .backward) := (a, t) then
    guard (["__reversed__", "$reverse"].contains m)
    return ← env.pointingIterator prog "_ReversedIter" reads (.place p)
  -- Whether the iterator owns what it walks: the call says so, or no place holds it.
  let place := env.inPlace prog a t
  let (owns, e) := match a with
    | .call f [e] => if f == keptArgument then (false, e) else if f == givenArgument then (true, e) else (!place, a)
    | _ => (!place, a)
  let e := if e matches .list .unknown _ then (env.retype prog t e).1 else e
  -- The views in a list or an array name what they show (#1820).
  let (e, t) := if t matches .list (.listIter (.struct "$text") (.view _)) | .array (.listIter (.struct "$text") (.view _)) _ then
    let (e, u) := env.heldElement prog (e, some t); (e, u.getD t) else (e, t)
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

/-- The iterator `a` of the type `t`, as an iterator function takes it when it copies its
iterators, or owns them when `own` holds: one that a variable holds is not copied
before the call. A function that reads borrows `p^`, as any other does. -/
def TyEnv.givenIterator (prog : Program) (env : TyEnv) (reads own : Bool) (t : Ty) (a : Expr) : Option (Expr × Ty) :=
  -- A function that is given an iterator which a call makes may change what that walks.
  let a := if makesIterator a then .list t [a] else a
  if isIteratorTy t && copyingOf prog t != .implicit then some (a, t) else
  if isOptionalTy t then
    let a := match a with
      | .call f [e] => if f == keptArgument || f == givenArgument then e else a
      | a => a
    if own then some (match a with | .place p => .transfer p | a => a, iteratorOf "_OwnedOptionalIter" [t])
    else some (borrowedTransfer a, iteratorOf "_OptionalIter" [t])
  else
  env.iteratorOver prog reads t (match a with | .transfer p => if own then a else .place p | a => a) own

/-- The iterator of the type `t` that a function makes of the iterators `is` and what
else it is given, `more`. Of the arguments `args` it copies the iterators, or moves them
when `own` holds (`functionInits`). It makes one over any other argument itself, over an `Optional`
once it is called. What has pointers to iterators has no other initializer. -/
def givenIterators (t : Ty) (own : Bool) (args : List Expr) (is : List (Expr × Ty)) (more : List Expr) : Expr :=
  let given := (genericOf? (heldStruct (typeName t))) == some "_FlatIterator" || args.any fun | .callValue t _ [] => isIteratorTy t || (rangeType? t).isSome | _ => false
  let values := args.any fun | .callValue t _ [] => isOptionalTy t | _ => false
  let version := if values then 2 else if own then 1 else if is.any (optionalWalk? ·.2 |>.isSome) then 3 else 2
  let plain := !(given || values) || is.any fun (_, t) => (borrowedIterator? t).isSome
  let made := Expr.call (if plain then typeName t else overloadName (heldStruct (typeName t)) version) (is.map (·.1) ++ more)
  if holdsPointer t then .list t [made] else made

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
    let place (a : Expr) : Bool := a matches .callValue _ (.place _) []
    let over (reads : Bool) (a : Expr) (own : Bool) : Option (Expr × Ty) := match a with
      | .callValue t a [] => env.givenIterator prog reads own t a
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
      let make (g : Name) (is : List (Expr × Ty)) (own : Bool) (more : List (Expr × Ty)) (last : List Expr) : Expr × Ty :=
        let t := iteratorOf g ((is ++ more).map (·.2))
        (givenIterators t own args is (more.map (·.1) ++ last), t)
      let one (reads : Bool) (a : Expr) (more : List (Expr × Ty)) (last : List Expr) : Option (Expr × Ty) := do
        return make g [← over reads a !(place a)] (!place a) more last
      match f, args with
      | "zip", args => do
        let own := (env.iterablesOwned prog (iterables args)).getD false
        let is ← args.mapM fun
          | a@(.callValue t e []) =>
            if !own && (isIteratorTy t && copyingOf prog t != .implicit || isOptionalTy t) then
              env.pointerTo prog true (match e with
                | .transfer p => .place p
                | .call f [e'] => if f == keptArgument then e' else e
                | e => e)
            else over true a own
          | _ => none
        return make g is own [] []
      | "product", args => do
        let own := (env.productOwned prog (iterables args)).getD false
        let is ← args.zipIdx.mapM fun (a, k) => over (sharedPlace args k) a own
        if is.length < 3 then return make g is own [] []
        -- That of the last two, then of the one before them and that, and so on.
        let last :: before := is.reverse.map (·.2) | none
        let t := before.zipIdx.foldl (init := last) fun all (t, k) =>
          let pair := iteratorOf g [t, all]
          if k == 0 then pair else iteratorOf "_FlatIterator" [pair]
        return (givenIterators t own args is [], t)
      | "map", [a, .callValue h fn []] | "filter", [a, .callValue h fn []] | "take_while", [a, .callValue h fn []]
      | "drop_while", [a, .callValue h fn []] => one true a [(fn, h)] []
      | "enumerate", [a, n] => one false a [] [n]
      | "take", [a, n] | "drop", [a, n] => one true a [] [n]
      | "cycle", [a] => one false a [] []
      | "count", [n, step] => return make g [] false [] [n, step]
      | "repeat", [.callValue t e [], n] =>  return make g [] false [(borrowedTransfer e, t)] [n]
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

/-- What the expression `r` is that a statement evaluates and drops: `s.__reversed__()` of a
view makes its iterator there too, as anywhere outside the head of a loop. The index of a constant vector,
which is an error, is one only where it is used. -/
def TyEnv.unkeptValue (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Expr × Option Ty :=
  match r.1 with
  | .call f [.call g [x]] => if f == machineIndexName && constantVectorIndex g x then (indexConstant 0, r.2) else r
  | .call f _ => if f == reversedArgument then env.iteratorValue prog r else r
  | _ => r

/-- The methods of a dictionary that make an iterator over it, with its kind. -/
def entriesMethods : List (Name × Name) := [("keys", "_KeyIter"), ("values", "_ValueIter"), ("items", "_EntryIter")]

/-- Whether `t` walks a range of floating-point numbers from its end, which does not
say how many are left. -/
def unboundedRange (prog : Program) (t : Ty) : Bool :=
  backwardRange (.place (.var "")) t && (iteratorElem? prog t).any fun
    | .num (.int _) => false
    | _ => true

/-- The call with `args` of such a method of the dictionary `p`, which takes none. -/
def wrongEntriesCall (p : Place) (args : List (Expr × Option Ty)) : Expr := .method p "$size" (args.map (borrowedTransfer ·.1))

/-- The iterator that the method `m` of the place `p` of the type `t` gives: over a
dictionary for `keys`, `values` and `items`, over a range from its end for `__reversed__`, and over a
view for `__iter__`. -/
def TyEnv.entriesCall? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  let t ← t
  if m == "bounds" && unboundedRange prog t then return (.call (unmetMark ++ m) [.place p], none)
  if let (some r, "bounds", true) := (rangeType? t, m, args.get.isEmpty) then
    let e := match p with | .deref _ e => e | p => .place p
    if !(r.elem matches .num (.int _)) then return (.call (unmetMark ++ m) [borrowedTransfer e], none)
    -- What `enumerate` makes of a range says of it how many are left.
    let u := iteratorOf "_Enumerate" [t]
    return (.method (.deref "$refWalk" (construction u [e, .int 0])) m [], some (tupleOf [.int, optionalOf .int]))
  if m == "__reversed__" && ((rangeType? t).isSome || backwardRange (.place p) t) && args.get.isEmpty then
    let e := match p with | .deref _ e => e | p => .place p
    return env.iteratorValue prog (← env.iteratorCall prog "reversed" [(e, some t)] fun _ => none)
  let walked := match t with
    | .listIter _ (.view _) => !isTextSpan t
    | .array .. => true
    | _ => (collectionEntry? prog t).isSome || isOptionalTy t
  if m == "__iter__" && walked && args.get.isEmpty then
    return (← env.iteratorOver prog false t (.place p)).map id some
  let g ← entriesMethods.lookup m
  guard (isDictTy t || isCounterTy t)
  if !args.get.isEmpty then return (wrongEntriesCall p args.get, none)
  -- `values` asks for values that can be copied.
  if m == "values" && isDictTy t then
    let unproven := lacksEvidence prog t m 0
    if unproven || (Check.heldTypes prog 4 t).any (copyingOf prog · == .none) then return (.call (unmetCallee unproven m) [.place p], none)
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

/-- Whether a loop over a value of the type `t`, a dictionary, a set or the iterator over its keys, gives keys of a
type parameter. No bound but `KeyElement` tells that these can be copied into a list. -/
def givesKeys (p : Program) (t : Ty) : Bool :=
  let walked := match t with
    | .struct s => if !s.startsWith "_KeyIter[" then some t else match appliedArguments p s with
      | some (.listIter u _ :: _) => some u
      | _ => none
    | _ => none
  match walked with
  | some u@(.struct s) => (isDictTy u || isSetTy u) && match appliedArguments p s with
    | some (.struct k :: _) => p.structs.any fun sd => sd.archetype && k == sd.name && !sd.conformances.contains "KeyElement"
    | _ => false
  | _ => false

/-- The call `iter(x)` of the prelude on the inferred `x`, a list, an array or a
view, and `List(x)`, `any(x)` and `all(x)` of an iterator that a variable holds, or
`List(x)` of the iterator over a dictionary, a set or an optional value `x`. -/
def TyEnv.iterValue? (prog : Program) (env : TyEnv) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  if f == iterCall then
    let [(e, some t)] := args.get | none
    return ← (env.iteratorOver prog false t e).map fun (e, t) => (e, some t)
  if f == "any" || f == "all" then
    guard (builtinName prog f)
    let [(e, some t)] := args.get | none
    guard (isIteratorTy t && (iteratorElem? prog t).any (isBoolable prog))
    let p := match e with
      | .place p => if copyingOf prog t == .none then p else walkedPlace e
      | e => walkedPlace e
    return (.method p ("$" ++ f) [], some .bool)
  guard ((f == "iter" || f == "List" || f.startsWith "List[") && (builtinName prog f || (f.startsWith "List" && (findStruct prog "List").isNone && (findFun prog "List").isNone)))
  let [(e, some t)] := args.get | none
  if f == "iter" then
    guard (t matches .list _ | .array .. | .listIter _ (.view _) || (collectionEntry? prog t).isSome || isOptionalTy t)
    let some (e, t) := env.iteratorOver prog false t e | return (.call (iteratorCallee f) [e], none)
    return (e, some t)
  if givesKeys prog t then return (.call (unprovenMark ++ "__init__") [borrowedTransfer e], none)
  let u ← iteratorElem? prog t <|> collectionElem? prog t
  guard (f == "List" || appliedName "List" [Print.tyText u] == f)
  -- One that cannot be copied is no iterable that a list is made of.
  if copyingOf prog t == .none then return (.call (noMatchName "List") [borrowedTransfer e], none)
  if unboundedRange prog t then return (.call (unmetMark ++ "List") [borrowedTransfer e], none)
  if !isIteratorTy t then
    -- A program that sees each copy and move also sees those of the iterator.
    guard (prog.structs.any fun sd => sd.copyInit.isSome || sd.moveInit.isSome)
    guard ((collectionEntry? prog t).isSome || isOptionalTy t)
    return (.call (functionName "listWalked" [Print.tyText t, Print.tyText u]) [borrowedTransfer e], some (.list u))
  let p := match e with
    | .place p => p
    | .transfer p => .transferred p
    | e => .deref "$refWalk" e
  pure (.method p "$listed" [], some (.list u))

end MojoGrimoire.Parse
