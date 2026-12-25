import MojoGrimoire.Interp.ListMoves
import MojoGrimoire.Interp.HeldComparison
import MojoGrimoire.Interp.Unwind
import MojoGrimoire.Interp.Range
import MojoGrimoire.Interp.ViewMethods

/-!
The methods of a list that change its elements in place or read them,
beyond `append` and `pop` (`MojoGrimoire.Interp.listMethodOn`), as
`List` runs them (#427), and an array's `unsafe_get`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The side of the operand `e`: a place is located, and read there; any
other operand is evaluated. -/
def sideOf (locate : Place → EvalM Ref) (eval : Expr → EvalM Value) : Expr → EvalM Side
  | .place p => do let r ← locate p; pure (some r, ← readRef r)
  | e => do pure (none, ← eval e)

/-- The type of the elements of a sequence of type `t`. -/
def seqElem : Ty → Ty
  | .list u | .array u _ | .listIter u (.view _) => u
  | _ => .unknown

/-- Equality through Equatable of operands of type `t`: scalars by value,
sequences by length and then in order, pointers by address, and structs through their
implementation. `viaNe` uses the negated `__ne__` to test fields and
sequence elements for equality. A `List` read from the same place on both
sides is equal to itself, and none of its elements is compared, while an
`Array` compares its elements all the same (#1397). A struct method that borrows both of
its arguments gets their places, so a list is equal to itself there too; any
other gets copies. -/
def elementsEqual (prog : Program) (call : FunDecl → List Arg → EvalM Result) :
    Nat → Bool → Ty → Side → Side → EvalM Bool
  | 0, _, _, _, _ => fail .outOfFuel
  | n + 1, _, t, (xr, .list xs _), (yr, .list ys _) =>
    if t matches .list _ && xr.isSome && xr == yr then pure true else
    if xs.length != ys.length then pure false else
      ((List.range xs.length).zip (xs.toList.zip ys.toList)).allM fun (i, x, y) =>
        elementsEqual prog call n true (seqElem t) (below xr (.elem i), x) (below yr (.elem i), y)
  | _ + 1, viaNe, _, (xr, a@(.struct s _)), (yr, b) => do
    let m := if viaNe then "__ne__" else "__eq__"
    let some fd := (findStruct prog s).bind (findMethod · m) | stuck "no equality method"
    let arg : Option Ref → Value → Arg
      | some r, v => if fd.params.all (·.conv == .read) then .place r else .value v
      | none, v => .value v
    let .value v ← call fd [arg xr a, arg yr b] | stuck "equality returned a reference"
    pure ((← asBool v) != viaNe)
  | _ + 1, _, .listIter u _, (_, .pointer a), (_, .pointer b) => do pure ((← a.order u b) == 0)
  | _ + 1, _, _, (_, a), (_, b) => do asBool (← binary .eq a b)

/-- Run the field comparison of the derived equality method in declaration
order, stopping at the first inequality. Its two arguments are the borrowed
parameters of that method: the receiver at `r`, and the side of the
other (`sideOf`). Each field is compared as its declared type says. -/
def compareFields (prog : Program) (equal : Ty → Side → Side → EvalM Bool) (r : Ref)
    (side : Expr → EvalM Side) (args : List Expr) (before : EvalM Unit)
    (finish : EvalM Value → EvalM Unit) : EvalM Result := do
  let [other] := args | stuck "field comparison needs two operands"
  let .struct s xs ← readRef r | stuck "expected a struct"
  let (o, .struct _ ys) ← side other | stuck "expected a struct"
  before
  let b ← (xs.zip ys).allM fun ((f, x), (_, y)) =>
    equal ((fieldOf prog (.struct s) f).toOption.getD .unknown)
      (below (some r) (.field f), x) (below o (.field f), y)
  finish (pure (.bool b))
  pure (.value (.bool b))

/-- Whether the list method `m` takes its arguments `read`, in the place
they are in: `__eq__`, `resize`, `_unchecked_grow`, `index`, `count`, `__contains__`, and `extend` by a span, and
the methods of a `view` that read an element or other elements. -/
def readsInPlace (view : Bool) (m : Name) : Bool :=
  (BinOp.ofMethod m).any compares ||
  m == "resize" || m == "_unchecked_grow" || listMethodName m == "index" ||
    m == "count" || m == "__contains__" || extendsBySpan m || view &&
      (searchesView m || m == "fill" || viewMethodName m == "copy_from")

/-- The operand of the argument `e` of a list method. One that the method
reads in place (`inPlace`) borrows the place $`p` of a transfer
$`p\hat{}`. -/
def listOperand (operand : Expr → EvalM Operand) (inPlace : Bool) : Expr → EvalM Operand
  | .transfer p => operand (if inPlace then .place p else .transfer p)
  | e => operand e

/-- The side of the argument that gives `r`, with the value it leaves to
destroy once the call is done: a struct or a list that the argument makes,
as Mojo destroys a temporary passed to a `read` parameter (#910). A place
or a returned reference is read in place, and its side keeps that place. -/
def sideOfResult : Result → EvalM (Side × Option Value)
  | .ref r => do pure ((some r, ← readRef r), none)
  | .value v => pure ((none, v), if v matches .struct .. | .list .. then some v else none)

/-- What the operand `o` gives once it is read: the place it is in, the
reference or the value that the getter of a subscript read late returns
(`getter`), or the value that `load` reads. -/
def loadResult (load : Operand → EvalM Value)
    (getter : FunDecl → List Pending → (pre early post : List Place) → EvalM Result) :
    Operand → EvalM Result
  | .loc r => pure (.ref r)
  | .getter fd args pre early post => getter fd args pre early post
  | o => .value <$> load o

/-- When the method `m` of a list reads the argument `e`, whose operand is
`o`: the bounds of a slice in their order, and any other argument as
argument of a call (`Operand.rank`), except that a place written as a
one-element literal, `[k]`, is read in its turn among the subscripts read
late. -/
def listArgRank (m : Name) (e : Expr) (o : Operand) : Nat :=
  if (sliceOf m).isSome then 2
  else if (e matches .list .int [_]) && (o matches .loc _) then 1
  else o.rank

/-- The values of the arguments `args` of the list method `m`, and the
temporaries among them to destroy once it is done (`sideOfResult`). A value
read from a place is copied with `copy`. Every
argument is an operand (`listOperand`), read by `load` (`loadResult`) once
all of them are evaluated, in the order of `listArgRank` (#1430). -/
def listArgs (operand : Expr → EvalM Operand) (load : Operand → EvalM Result)
    (drop : Value → EvalM Unit) (copy : Value → EvalM Value) (view : Bool) (m : Name) (args : List Expr) :
    EvalM (List Side × List Value) := do
  let inPlace := readsInPlace view m
  let prepare (e : Expr) := do pure (e, ← listOperand operand inPlace e)
  let rank := fun o : Expr × Operand => listArgRank m o.1 o.2
  let read (o : Expr × Operand) : EvalM (Side × Option Value) := do
    let r ← load o.2
    if inPlace then sideOfResult r else match r with
      | .ref r => do pure ((none, ← copy (← readRef r)), none)
      | .value v => pure ((none, v), none)
  let ss ← match listMethodName m, args with
    | "index", e :: bounds => do
      let first ← prepare e
      let pending := Thunk.mk fun _ => (searchTemps first.2).reverse
      let rest ← dropOnRaise drop pending (bounds.mapM prepare)
      -- A getter read before the bounds can itself make a new temporary.
      if rank first == 1 then
        let value ← dropOnRaise drop pending (read first)
        let made := Thunk.mk fun _ => value.2.toList
        pure (value :: (← dropOnRaise drop made (loadFirst rank read rest)))
      else dropOnRaise drop pending (loadFirst rank read (first :: rest))
    | _, _ => do loadFirst rank read (← args.mapM prepare)
  pure (ss.map (·.1), ss.filterMap (·.2))

/-- A requested length or capacity must be within its operation's bounds.
Growth alone cannot shorten a list, reallocation must fit the elements,
and shrinking cannot add elements (#910, #1223). -/
def newLength (n : Int) (minimum : Nat := 0) (maximum : Option Nat := none) : EvalM Nat :=
  if n < minimum || maximum.any (n > ·) then fail .indexOutOfBounds else pure n.toNat

/-- Calls the method `m` of the list at `r` with the values `vs` of its
arguments, and destroys with `drop` the elements that it takes out of the
list. `extend` appends the elements of a moved list or copies of those
of an array passed as a span. The scalar overload appends one `Int`.
`insert` puts its element before the one at its index, which may
also be the length, and fails at any other index, a negative one
included; `clear` empties the list, then destroys its elements in order,
and so does `__deinit__`, whose receiver the program may not use
afterwards;
`reverse` reverses their order; `__len__` gives the length, `__bool__`
whether the list holds an element, `count` how many of its elements equal
its argument, and `__contains__` whether one does, comparing them in
order. `swap_elements` swaps the elements at its two indices; `shrink`
keeps the first elements and destroys the others, first first; `resize`
does so too, or appends copies of its element up to the new length;
`unsafe_get` gives the element at its index, and an array's, named
`arrayGetName`, a reference to it, as a subscript does (#912);
`unsafe_set` puts its element there and destroys the one it replaces;
`byte_length` gives the length times the stride that its name holds
(`byteLengthName`), as an `Int`. The private storage methods (#1223) move
elements on reallocation, borrow the fill on growth and release a consumed
allocation only when its elements need no destruction. Annotations have
no observable effect after their arguments are evaluated. The fuel left at the call,
`fuel`, bounds the elements that `resize` appends, as it bounds the length
of a range (`rangeList`). The compiler's default
build checks none of these indices and lengths but `shrink`'s beyond the
length, so out of range they are undefined there; here, as in a checked
build (`-D ASSERT=all`), they fail at run time (#910). A strided slice
gives a new list (`stridedSlice`). The other methods are
`listMethodOn`'s. -/
def listMethodRun (equal : Bool → Ty → Side → Side → EvalM Bool) (drop : Value → EvalM Unit)
    (copy : Value → EvalM Value) (fuel : Nat) (elem : Ty) (r : Ref) (m : Name) (vs : List Value) (sides : List Side) : EvalM Result := do
  let needle := Thunk.mk fun _ => sides.head?.map fun (o, w) => (o, w.narrow)
  let found (e : Nat × Value) : EvalM Bool := do
    let some target := needle.get | stuck s!"{m} needs an element"
    equal false elem (below (some r) (.elem e.1), ← readValue e.2) target
  let value ← readRef r (elements := false)
  if let .listIter source size reverse := value then
    match m, vs with
    | "__iter__", [] | "$moveIterator", [] => return .ref (← alloc value)
    | "$positions", [] => return .value (rangeValue .zero ⟨0, size, 1⟩)
    | "$element", [k] =>
      let i ← position size (← asInt k)
      let j := if reverse then size - 1 - i else i
      let .list live _ ← readRef source (elements := false) | fail .indexOutOfBounds
      if live[j]?.isNone then fail .indexOutOfBounds
      return .ref { source with path := source.path ++ [.elem j] }
    | _, _ => stuck "unknown list iterator method"
  if let .view origin first length := value then
    return ← viewMethodRun (equal false elem) (equal true elem) drop copy origin first length m sides
  let .list es cap := value | stuck s!"{m} on a value that is not a list"
  if let some s := (sliceOf m).filter (!·.strided) then
    return .ref (← alloc (← viewSlice s r 0 es.length vs))
  match m, vs with
  | "capacity", [] => pure (.value (.int cap))
  | "_realloc", [k] | "_grow_amortized", [k] => do
    let n ← newLength (← asInt k) (if m == "_realloc" then es.length else 0)
    let size := if m == "_realloc" then n else grownCapacity cap n
    if size != cap then writeRef r (.refilled es cap es size)
    pure (.value .none)
  | "_unsafe_assume_destroyed_and_deallocate", [] => do
    unless es.toList.all Value.empty || trivialType (← get).trivial.get elem do fail .indexOutOfBounds
    writeRef r .uninit
    pure (.value .none)
  | "_annotate_new", [] | "_annotate_delete", [] | "_annotate_increase", []
  | "_annotate_increase", [_] | "_annotate_shrink", [_] => pure (.value .none)
  | "reserve", [k] => do
    let requested := (← asInt k).toNat
    if cap < requested then writeRef r (.refilled es cap es requested)
    pure (.value .none)
  | "insert", [k, v] => do
    let i ← position (es.length + 1) (← asInt k)
    writeRef r (.refilled es cap (.ofList (es.toList.insertIdx i v)) (grownCapacity cap (es.length + 1)))
    pure (.value .none)
  | "$put", [k, v] => do
    let i ← position (es.length + 1) (← asInt k)
    let es' := if i == es.length then es.push v else .ofList (es.toList.insertIdx i v)
    writeRef r (.list es' (grownCapacity cap (es.length + 1)))
    pure (.value .none)
  | "clear", [] | "__deinit__", [] => do
    writeRef r (.refilled es cap .empty (if m == "clear" then cap else 0))
    es.forM drop
    pure (.value .none)
  | "reverse", [] => do
    writeRef r (.refilled es cap (.ofList es.toList.reverse))
    pure (.value .none)
  | "$intoIter", [] => do pure (.value (← take r))
  | "__iter__", [] | "$iterate", [] | "__reversed__", [] | "$reverse", [] => do
    pure (.ref (← alloc (.listIter r es.length (m == "__reversed__" || m == "$reverse"))))
  | "$takeFirst", [] => do
    let some v := es[0]? | fail .indexOutOfBounds
    writeRef r (.list (es.drop 1) cap)
    pure (.value v)
  | "__len__", [] => do pure (.value (.int es.length))
  | "$remaining", [] | "__bool__", [] => do pure (.value (.bool !es.isEmpty))
  | "index", _ :: bounds | "index$none", _ :: bounds => do
    let len := es.length
    let bound (v : Value) : EvalM Nat := do pure (sliceBound len 1 (← asInt v)).toNat
    let start ← bounds[0]?.elim (pure 0) bound
    let stop ← match (bounds[1]? : Option Value) with
      | none | some Value.none => pure len
      | some v => bound v
    for i in [start:stop] do
      let some e := es[i]? | break
      if ← found (i, e) then return .value (.int i)
    throw (raiseText "ValueError: Given element is not in list")
  | "count", [_] => do
    let same ← es.toList.zipIdx.filterM fun (e, i) => found (i, e)
    pure (.value (.int same.length))
  | "__contains__", [_] => do
    pure (.value (.bool (← es.toList.zipIdx.anyM fun (e, i) => found (i, e))))
  | "swap_elements", [a, b] => do
    let i ← position es.length (← asInt a)
    let j ← position es.length (← asInt b)
    let (some x, some y) := (es[i]?, es[j]?) | stuck "swap_elements out of range"
    writeRef r (.list ((es.set i y).set j x) cap)
    pure (.value .none)
  | "shrink", [k] => do
    let n ← newLength (← asInt k) (maximum := some es.length)
    writeRef r (.list (es.take n) cap)
    (es.drop n).forM drop
    pure (.value .none)
  | "resize", [k, v] | "_unchecked_grow", [k, v] => do
    let len := es.length
    let n ← newLength (← asInt k) (if m == "_unchecked_grow" then len else 0)
    if n < len then
      writeRef r (.list (es.take n) cap)
      (es.drop n).forM drop
    else if len < n then
      if fuel < n - len then fail .outOfFuel
      let made ← if v matches .struct .. | .list .. then do
          pure (es.append ((← (List.replicate (n - len) v).mapM copy).map Value.narrow))
        else pure (es.pushMany (n - len) v)
      writeRef r (.refilled es cap made (grownCapacity cap n))
    pure (.value .none)
  | "unsafe_get", [k] => do
    let some e := es[← position es.length (← asInt k)]? | stuck "unsafe_get out of range"
    pure (.value (← readValue e))
  | "unsafe_set", [k, v] => do
    let i ← position es.length (← asInt k)
    let some old := es[i]? | stuck "unsafe_set out of range"
    writeRef r (.list (es.set i v) cap)
    drop old
    pure (.value .none)
  | "$build", [v] | "extend$int", [v] => listMethodOn r es cap "append" [v]
  | "$take", [k] => listMethodOn r es cap "pop" [k]
  | m, [k] =>
    if m == "extend" || extendsBySpan m then do
      let .list other _ := k | stuck "extend needs a list or an array"
      writeRef r (.refilled es cap (es.append other.toList) (grownCapacity cap (es.length + other.length)))
      pure (.value .none)
    else if m == arrayGetName then do
      let j ← position es.length (← asInt k)
      pure (.ref { r with path := r.path ++ [.elem j] })
    else match sliceOf m with
      | some s => do pure (.value (← stridedSlice s es [k]))
      | none => listMethodOn r es cap m [k]
  | m, [] =>
    match byteLengthSize m with
    | some k => do pure (.value (.int (wrap ↑(es.length * k))))
    | none => listMethodOn r es cap m []
  | m, vs => match sliceOf m with
    | some s => do pure (.value (← stridedSlice s es vs))
    | none => listMethodOn r es cap m vs

/-- Runs `p.__init__(args)` on a list. With one iterable, `source` builds
the same list as `List[u](args)`. No argument gives the empty list. The
receiver is located, with its indices and their effects, only when the call
evaluates it (`evaluatedReceiver`), and is left as it is (#1222). -/
def listInit (locate : Place → EvalM Ref) (source : Expr → EvalM Value) (p : Place)
    (args : List Expr) : EvalM Value := do
  if evaluatedReceiver p then discard (locate p)
  match args with
  | [a] => source a
  | _ => pure (.packed [])

/-- The value of the call `p.m(args)` in the variables `env` when it is a
method of a range, which `rangeCall` runs with the receiver located by
`locate` and the arguments read by `load`, or `__init__`, which `listInit`
runs with `source`; none for any other method. -/
def builtinMethod (prog : Program) (env : Env) (locate : Place → EvalM Ref)
    (load : List Param → List Expr → EvalM (List Arg)) (source : Expr → EvalM Value)
    (p : Place) (m : Name) (args : List Expr) : EvalM (Option Value) := do
  let range := if boundRangeMethod m then (placeTy prog env p).bind rangeType? else none
  if let some t := range then return some (← rangeCall prog t (← locate p) m args load)
  if m == "__init__" then return some (← listInit locate source p args)
  pure none

/-- Runs the call of the method `m` of the list at `r` with the arguments
`args`: reads them (`listArgs`), runs `before`, which drops the places
that the call ends, calls the method (`listMethodRun`) with the fuel
`fuel`, gives its result to `finish`, which releases what the call made,
and destroys with `drop` the temporaries that the arguments made, last. The
elements of a span that extends the list, and those that a strided slice
takes, are copied with `copy`, and `move` moves the elements
(`withMoves`). -/
def listCall (equal : Bool → Ty → Side → Side → EvalM Bool) (t : Option Ty)
    (operand : Expr → EvalM Operand) (load : Operand → EvalM Result) (drop : Value → EvalM Unit)
    (copy : Value → EvalM Value) (move : Option (Value → EvalM Value)) (before : EvalM Unit) (finish : EvalM Value → EvalM Unit) (fuel : Nat) (r : Ref) (m : Name) (args : List Expr) :
    EvalM Result := do
  let m := if (toArrayLength? m).isSome || m == "__iter__" && (t matches some (.listIter _ .consuming))
    then "$intoIter" else m
  let (ss, ts) ← listArgs operand load drop copy (t.any isView) m args
  before
  let elem := seqElem (t.getD .unknown)
  let res ← dropOnRaise drop (Thunk.mk fun _ => ts) <|
    if let (some (t, op), [s]) := (heldComparison? t m, ss) then do
      pure (.value (← heldComparison equal t op (some r, ← readRef r) s))
    else withMoves move r m (ss.map (·.2)) do
    let ss ← if extendsBySpan m then ss.mapM fun (o, v) => do pure (o, ← copy (← shownList v)) else pure ss
    listMethodRun equal drop copy fuel elem r m (ss.map (·.2)) ss
  let res ← match res with
    | .value v => if (sliceOf m).isSome then .value <$> copy v else pure res
    | _ => pure res
  finish (pure res.owned)
  ts.forM drop
  pure res

end MojoGrimoire.Interp
