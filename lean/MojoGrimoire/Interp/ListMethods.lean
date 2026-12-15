import MojoGrimoire.Interp.Prepare
import MojoGrimoire.Interp.Slices

/-!
The methods of a list that change its elements in place or read them,
beyond `append` and `pop` (`MojoGrimoire.Interp.listMethodOn`), as the
standard library's `List` runs them (#427), and an array's `unsafe_get`
(#912).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- An operand of an equality: its value, and the place that it is read
from, when it is one. -/
abbrev Side := Option Ref × Value

/-- The place one `step` below the place `r`, if there is one. -/
def below (r : Option Ref) (step : Step) : Option Ref :=
  r.map fun r => { r with path := r.path ++ [step] }

/-- The side of the operand `e`: a place is located, and read there; any
other operand is evaluated. -/
def sideOf (locate : Place → EvalM Ref) (eval : Expr → EvalM Value) : Expr → EvalM Side
  | .place p => do let r ← locate p; pure (some r, ← readRef r)
  | e => do pure (none, ← eval e)

/-- The type of the elements of a sequence of type `t`. -/
def seqElem : Ty → Ty
  | .list u | .array u _ => u
  | _ => .unknown

/-- Equality through Equatable of operands of type `t`: scalars by value,
sequences by length and then in order, and structs through their
implementation. `viaNe` uses the negated `__ne__` to test fields and
sequence elements for equality. A `List` read from the same place on both
sides is equal to itself, and none of its elements is compared, while an
`Array` compares its elements all the same (#1397). A struct method that borrows both of
its arguments is passed the places they are read from, so a list that
it compares with itself is found equal too; any other is passed copies.
Both struct arguments are read, so no destruction is needed. -/
def elementsEqual (prog : Program) (call : FunDecl → List Arg → EvalM Result) :
    Nat → Bool → Ty → Side → Side → EvalM Bool
  | 0, _, _, _, _ => fail .outOfFuel
  | n + 1, _, t, (xr, .list xs), (yr, .list ys) =>
    if t matches .list _ && xr.isSome && xr == yr then pure true else
    if xs.length != ys.length then pure false else
      ((List.range xs.length).zip (xs.zip ys)).allM fun (i, x, y) =>
        elementsEqual prog call n true (seqElem t) (below xr (.elem i), x) (below yr (.elem i), y)
  | _ + 1, viaNe, _, (xr, a@(.struct s _)), (yr, b) => do
    let m := if viaNe then "__ne__" else "__eq__"
    let some fd := (findStruct prog s).bind (findMethod · m) | stuck "no equality method"
    let arg : Option Ref → Value → Arg
      | some r, v => if fd.params.all (·.conv == .read) then .place r else .value v
      | none, v => .value v
    let .value v ← call fd [arg xr a, arg yr b] | stuck "equality returned a reference"
    pure ((← asBool v) != viaNe)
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

/-- The element that `resize`, `count` or `__contains__` takes `read`, and the value it leaves to
destroy once the call is done: a struct or a list that the argument makes,
as Mojo destroys a temporary passed to a `read` parameter (#910). A
transfer $`p\hat{}` borrows $`p`, and a place or a returned reference is
read in place, and its side (`Side`) keeps that place. -/
def resizeArg (locate : Place → EvalM Ref) (result : Expr → EvalM Result) :
    Expr → EvalM (Side × Option Value)
  | .transfer p | .place p => do let r ← locate p; pure ((some r, ← readRef r), none)
  | e => do
    match ← result e with
    | .ref r => pure ((some r, ← readRef r), none)
    | .value v => pure ((none, v), if v matches .struct .. | .list _ then some v else none)

/-- The values of the arguments `args` of the list method `m`, and the
temporaries among them to destroy once it is done (`resizeArg`). An array
passed as a span to `extend` is read like the fill argument of `resize`. The
element that `count` and `__contains__` take `read` is read as a
comparison method reads its argument, so a transfer $`p\hat{}` borrows
$`p` (`resizeArg`). Every other argument is an operand, and so is a
subscript read late (`late`): they are read once every argument is
evaluated (`Operand.rank`, #1430). -/
def listArgs (late : Expr → Bool) (locate : Place → EvalM Ref) (operand : Expr → EvalM Operand)
    (load : Operand → EvalM Value) (result : Expr → EvalM Result) (m : Name) (args : List Expr) :
    EvalM (List Side × List Value) := do
  let sided := m == "resize" || m == "count" || m == "__contains__" || (extendSpanLength m).isSome
  let os ← args.mapM fun e => do
    if sided && !late e then pure (Sum.inl (← resizeArg locate result e))
    else pure (.inr (← operand e))
  let rs ← loadFirst (fun | .inl _ => 2 | .inr (o : Operand) => o.rank)
    (fun | .inl r => pure r | .inr o => do pure ((none, ← load o), none)) os
  pure (rs.map (·.1), rs.filterMap (·.2))

/-- The length `n` that `shrink` or `resize` gives a list of `len`
elements: a negative one fails at run time, as a checked build fails
(#910), and so does one beyond `len` when `grow` does not hold, as
`shrink` aborts. -/
def newLength (len : Nat) (n : Int) (grow : Bool) : EvalM Nat :=
  if 0 ≤ n && (grow || n ≤ len) then pure n.toNat else fail .indexOutOfBounds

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
(`byteLengthName`), as an `Int`. The fuel left at the call,
`fuel`, bounds the elements that `resize` appends, as it bounds the length
of a range (`rangeOf`). The compiler's default
build checks none of these indices and lengths but `shrink`'s beyond the
length, so out of range they are undefined there; here, as in a checked
build (`-D ASSERT=all`), they fail at run time (#910). A strided slice
gives a new list (`stridedSlice`). The other methods are
`listMethodOn`'s. -/
def listMethodRun (equal : Side → Side → EvalM Bool) (drop : Value → EvalM Unit) (fuel : Nat) (r : Ref) (m : Name) (vs : List Value)
    (sides : List Side) : EvalM Result := do
  let found (e : Nat × Value) : EvalM Bool := do
    let some (o, w) := sides.head? | stuck s!"{m} needs an element"
    equal (below (some r) (.elem e.1), ← readValue e.2) (o, w.narrow)
  let elements : EvalM (List Value) := do
    let .list es ← readRef r (elements := false) | stuck s!"{m} on a value that is not a list"
    pure es
  match m, vs with
  | "insert", [k, v] => do
    let es ← elements
    let i ← position (es.length + 1) (← asInt k)
    writeRef r (.list (es.insertIdx i v.narrow))
    pure (.value .none)
  | "clear", [] | "__deinit__", [] => do
    let es ← elements
    writeRef r (.list [])
    for e in es do drop e
    pure (.value .none)
  | "reverse", [] => do
    writeRef r (.list (← elements).reverse)
    pure (.value .none)
  | "__len__", [] => do pure (.value (.int (← elements).length))
  | "__bool__", [] => do pure (.value (.bool !(← elements).isEmpty))
  | "count", [_] => do
    let same ← (← elements).zipIdx.filterM fun (e, i) => found (i, e)
    pure (.value (.int same.length))
  | "__contains__", [_] => do
    pure (.value (.bool (← (← elements).zipIdx.anyM fun (e, i) => found (i, e))))
  | "swap_elements", [a, b] => do
    let es ← elements
    let i ← position es.length (← asInt a)
    let j ← position es.length (← asInt b)
    let (some x, some y) := (es[i]?, es[j]?) | stuck "swap_elements out of range"
    writeRef r (.list ((es.set i y).set j x))
    pure (.value .none)
  | "shrink", [k] => do
    let es ← elements
    let n ← newLength es.length (← asInt k) false
    writeRef r (.list (es.take n))
    for e in es.drop n do drop e
    pure (.value .none)
  | "resize", [k, v] => do
    let es ← elements
    let n ← newLength es.length (← asInt k) true
    if fuel < n - es.length then fail .outOfFuel
    writeRef r (.list (es.take n ++ List.replicate (n - es.length) v.narrow))
    for e in es.drop n do drop e
    pure (.value .none)
  | "unsafe_get", [k] => do
    let es ← elements
    let some e := es[← position es.length (← asInt k)]? | stuck "unsafe_get out of range"
    pure (.value (← readValue e))
  | "unsafe_set", [k, v] => do
    let es ← elements
    let i ← position es.length (← asInt k)
    let some old := es[i]? | stuck "unsafe_set out of range"
    writeRef r (.list (es.set i v.narrow))
    drop old
    pure (.value .none)
  | "extend$int", [v] => listMethodOn r "append" [v]
  | m, [k] =>
    if m == "extend" || (extendSpanLength m).isSome then do
      let .list other := k | stuck "extend needs a list or an array"
      writeRef r (.list ((← elements) ++ Value.narrowList other))
      pure (.value .none)
    else if m == arrayGetName then do
      let j ← position (← elements).length (← asInt k)
      pure (.ref { r with path := r.path ++ [.elem j] })
    else match sliceOf m with
      | some s => do pure (.value (← stridedSlice s (← elements) [k]))
      | none => listMethodOn r m [k]
  | m, [] =>
    match byteLengthSize m with
    | some k => do pure (.value (.int (wrap ↑((← elements).length * k))))
    | none => listMethodOn r m []
  | m, vs => match sliceOf m with
    | some s => do pure (.value (← stridedSlice s (← elements) vs))
    | none => listMethodOn r m vs

/-- Runs `p.__init__(args)` on a list: the new list that `List[u](args)`
gives, the elements of its one argument, read by `source`, or none. The
receiver is located, with its indices and their effects, only when the call
evaluates it (`evaluatedReceiver`), and is left as it is (#1222). -/
def listInit (locate : Place → EvalM Ref) (source : Expr → EvalM Value) (p : Place)
    (args : List Expr) : EvalM Value := do
  if evaluatedReceiver p then discard (locate p)
  match args with
  | [a] => source a
  | _ => pure (.list [])

/-- Runs the call of the method `m` of the list at `r` with the arguments
`args`: reads them (`listArgs`), runs `before`, which drops the places
that the call ends, calls the method (`listMethodRun`) with the fuel
`fuel`, gives its result to `finish`, which releases what the call made,
and destroys with `drop` the temporaries that the arguments made, last. -/
def listCall (equal : Ty → Side → Side → EvalM Bool) (t : Option Ty) (late : Expr → Bool) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (result : Expr → EvalM Result) (drop : Value → EvalM Unit) (before : EvalM Unit)
    (finish : EvalM Value → EvalM Unit) (fuel : Nat) (r : Ref) (m : Name) (args : List Expr) :
    EvalM Result := do
  let (ss, ts) ← listArgs late locate operand load result m args
  before
  let res ← listMethodRun (equal (seqElem (t.getD .unknown))) drop fuel r m (ss.map (·.2)) ss
  finish (pure res.owned)
  ts.forM drop
  pure res

end MojoGrimoire.Interp
