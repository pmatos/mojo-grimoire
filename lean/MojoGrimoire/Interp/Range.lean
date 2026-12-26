import MojoGrimoire.Check.ErrorTypes
import MojoGrimoire.Core.FloatRange
import MojoGrimoire.Interp.Args

/-!
Constructing and advancing ranges (#239). A range is a register-passable
struct. Its fields can change independently after construction. A list
or loop takes a snapshot, while an explicit step updates the range itself.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- An argument of a range constructor or method, loaded after the
argument expressions have run. -/
def rangeArg : Arg → EvalM Value
  | .value v => pure v
  | .temp r | .tempWith r _ _ => readRef r
  | .place _ => stuck "range reads its numbers by value"

/-- The integer that a value of an integer type is. -/
def asInteger : Value → EvalM Int
  | .num (.int x) => pure x.toInt
  | v => asInt v

/-- The floating-point number that a value is. -/
def asFloat : Value → EvalM ScalarFloat
  | .num (.float x) => pure x
  | _ => stuck "expected a floating-point number"

/-- Construct the value of the selected overload, whose integers have the
kind `k`. Only construction
clamps the end or replaces a zero stride with an empty progression. -/
def rangeValue (form : RangeForm) (r : IntRange) (idx : Int := 0) (k : IntKind := .int) : Value :=
  let t := RangeType.mk form (.num (.int k))
  let values := match form with
    | .zero => [0, max 0 r.stop]
    | .sequential => [r.start, max r.start r.stop]
    | .strided => if r.step == 0 then [0, 0, 1] else [r.start, r.stop, r.step]
  .struct t.name <| (t.fields.zipWith (fun field n => (field.1, integerValue k n)) values) ++
    (if form == .strided then [("idx", .int idx)] else [])

/-- Every element lies between the bounds. When both fit, avoid
wrapping each element of the list. The fuel bounds the list's length,
as it bounds the depth of evaluation. Check it before building any part
of the list, even when the length is too large for any machine. -/
def rangeList (fuel : Nat) (r : IntRange) (k : IntKind := .int) : StepM Value := do
  let n := r.length
  if fuel < n then fail .outOfFuel
  pure (.packed (r.foldr k (fun x es => integerValue k x :: es) []))

/-- The value of a call of `range` with these bounds, whose type is that of
the first. A range of floating-point numbers keeps its bounds and its step
as they are given, even a step of zero (#1028). -/
def rangeOf (form : RangeForm) (bounds : List Value) (idx : Int := 0) : EvalM Value := do
  match bounds with
  | [.num (.float a), b, s] =>
    let t := RangeType.mk .strided (.num (.float a.format))
    pure (.struct t.name [("start", .num (.float a)), ("end", b), ("step", s), ("idx", .int idx)])
  | _ =>
    let some r := IntRange.ofArgs (← bounds.mapM asInteger) | stuck "wrong number of bounds"
    let kind := match bounds with
      | .num (.int x) :: _ => x.kind
      | _ => .int
    pure (rangeValue form r idx kind)

/-- A live range, of integers or of floating-point numbers. The latter has
the position of its next element, and never moves its start. -/
inductive RangeState where
  | integers (progression : RangeProgression)
  | floats (range : FloatRange) (position : Int)

/-- Read one live range of integers as a progression. A unit-step cursor stops on
equality. If a field write put the end behind the position, lift the
end by one modulus for the count, then wrap the emitted integers
(D-0032). A strided range instead uses ordered bounds and a nonzero
`idx` exhausts it. The fields retain the order of `RangeType.fields`. -/
def rangeProgression (t : RangeType) (fs : List (Name × Value)) : EvalM RangeProgression := do
  match t.form, fs with
  | .zero, [("curr", a), ("end", b)] | .sequential, [("start", a), ("end", b)] =>
    let start ← asInteger a
    let stop ← asInteger b
    return .finite (IntRange.unit t.kind start stop)
  | .strided, [("start", a), ("end", b), ("step", s), ("idx", i)] =>
    let start ← asInteger a
    if (← asInt i) != 0 then return .finite ⟨start, start, 1⟩
    let stop ← asInteger b
    let step ← asInteger s
    return .strided t.kind start stop step
  | _, _ => stuck "invalid range fields"

/-- Read one live range. -/
def rangeState (t : RangeType) (fs : List (Name × Value)) : EvalM RangeState := do
  let .num (.float _) := t.elem | .integers <$> rangeProgression t fs
  let [("start", a), ("end", b), ("step", s), ("idx", i)] := fs | stuck "invalid range fields"
  return .floats ⟨← asFloat a, ← asFloat b, ← asFloat s⟩ (← asInt i)

/-- Whether a range of floating-point numbers has an element at the
position `i`. A count that no `Int` holds has no result that is the same in
every build. -/
def floatRangeHasNext (r : FloatRange) (i : Int) : EvalM Bool := do
  let some n := r.count?.filter IntKind.int.bounds.fits
    | throw (.outside "a range of floating-point numbers whose length no Int holds")
  pure (i < n)

/-- Both length spellings count from the live position in mathematical
integers (D-0008). A step written to zero reports zero even when a step
would repeat. Only an explicit query above Int.MAX remains outside the subset (#239).

For a range of floating-point numbers the start, the end and the step are each cut
to an `Int` first, so the length may differ from the number of elements. It is zero once an
element was taken. A number that no `Int` holds has no result that is the same in every build. -/
def rangeLength (t : RangeType) (fs : List (Name × Value)) : EvalM Value := do
  let r ← match ← rangeState t fs with
    | .integers r => pure r
    | .floats r i =>
      if i != 0 then return .int 0
      let some [a, b, s] := [r.start, r.stop, r.step].mapM (·.value.truncate?.filter IntKind.int.bounds.fits)
        | throw (.outside "the length of a range of floating-point numbers that no Int holds")
      pure (.strided .int a b s)
  let .finite r := r | return .int 0
  let n := r.length
  unless IntKind.int.bounds.fits n do throw (.outside "a range length above Int.MAX")
  pure (.int n)

/-- Read the live fields of an explicit range or a loop's private copy. -/
def readCursor (slot : Ref) : EvalM (RangeType × RangeState) := do
  let .struct s fs ← readRef slot | stuck "invalid range cursor"
  let some t := rangeType? (.struct s) | stuck "expected a range"
  pure (t, ← rangeState t fs)

/-- Write the position, preserving every other field. -/
def writePosition (slot : Ref) (t : RangeType) (pos : Int) : EvalM Unit := do
  let head := if t.form == .zero then "curr" else "start"
  writeRef ⟨slot.loc, slot.path ++ [.field head]⟩ (integerValue t.kind pos)

/-- Write the field `idx` of a strided range. -/
def writeIdx (slot : Ref) (i : Int) : EvalM Unit :=
  writeRef ⟨slot.loc, slot.path ++ [.field "idx"]⟩ (.int i)

/-- The error of an iterator that has nothing left, of the type that `stopTy` gives. -/
def noneLeft (prog : Program) : Signal :=
  if (Check.findStruct prog Check.stopName).isSome then .raised (.struct Check.stopName []) (.struct Check.stopName)
  else raiseText Check.stopName

/-- Take a single element from the caller's range. Even the last step
adds the full stride, so a strided cursor can pass the end. Only a
strided cursor sets an exhaustion flag when the sum wraps. A range of
floating-point numbers counts its elements in that field instead. -/
def advanceRange (prog : Program) (slot : Ref) : EvalM Value := do
  let (t, state) ← readCursor slot
  match state with
  | .integers (.repeating value) => pure (integerValue t.kind value)
  | .integers (.finite r) =>
    let some (next, setIdx) := r.advance? t.kind (.live t.form) | throw (noneLeft prog)
    writePosition slot t next
    if setIdx then writeIdx slot 1
    pure (integerValue t.kind r.start)
  | .floats r i =>
    unless ← floatRangeHasNext r i do throw (noneLeft prog)
    writeIdx slot (wrap (i + 1))
    pure (.num (.float (r.element i)))

/-- Indexing starts at zero in the one-argument form, regardless of
the cursor, and an index of `Int` wraps to the element type.
In the other forms it uses the start and the stride, even
when the exhaustion flag is set. The index need not lie within the
remaining length (#239). -/
def rangeIndex (t : RangeType) (fs : List (Name × Value)) (i : Int) : EvalM Value := do
  match t.form, fs with
  | .zero, _ => pure (integerValue t.kind i)
  | .sequential, ("start", a) :: _ =>
    pure (integerValue t.kind (t.kind.rangeIndex i (← asInteger a)))
  | .strided, ("start", .num (.float a)) :: ("end", b) :: ("step", s) :: _ =>
    pure (.num (.float (FloatRange.index ⟨a, ← asFloat b, ← asFloat s⟩ i)))
  | .strided, ("start", a) :: _ :: ("step", s) :: _ =>
    pure (integerValue t.kind (t.kind.rangeIndex i (← asInteger a) (some (← asInteger s))))
  | _, _ => stuck "invalid range fields"

/-- A named range constructor, iterator, step, length, getter or destructor. Calling
the constructor through a value does not overwrite that value. The
receiver of the getter is read after evaluating its argument. -/
def rangeCall (prog : Program) (t : RangeType) (r : Ref) (m : Name) (args : List Expr)
    (load : List Param → List Expr → EvalM (List Arg)) : EvalM Value := do
  let some sig := Check.rangeMethod t m args.length | stuck s!"unknown range method {m}"
  match m, ← load sig.params args with
  | "__init__", [a, b, s, idx] =>
    rangeOf t.form [← rangeArg a, ← rangeArg b, ← rangeArg s] (← asInt (← rangeArg idx))
  | "__init__", vs => rangeOf t.form (← vs.mapM rangeArg)
  | "__iter__", [] => readRef r
  | "__next__", [] => advanceRange prog r
  | "__deinit__", [] => pure .none
  | "__len__", [] =>
    let .struct _ fs ← readRef r | stuck "expected a range"
    rangeLength t fs
  | "__getitem__", [i] =>
    let .struct _ fs ← readRef r | stuck "expected a range"
    rangeIndex t fs (← asInt (← rangeArg i))
  | _, _ => stuck s!"bad range method call {m}"

/-- The range that the place `p` holds, with its type: a variable, or a part of one, or the
value of a call of the library's `range`, whose type the value itself tells. `locate` locates it. -/
def rangeReceiver (prog : Program) (env : Env) (locate : Place → EvalM Ref) (p : Place) :
    EvalM (Option (RangeType × Ref)) := do
  if let some t := (placeTy prog env p).bind rangeType? then return some (t, ← locate p)
  let fresh := match p with
    | .deref _ (.call f _) | .deref _ (.temp _ (.call f _)) => Check.builtinRange prog f
    | _ => false
  if !fresh then return none
  let r ← locate p
  let .struct s _ ← readRef r | stuck "expected a range"
  return (rangeType? (.struct s)).map (·, r)

/-- Build a list from one iterable, allocating for its length. A list
or array already holds its elements, while a range produces them from
the snapshot. Both `List[u](e)` and `xs.__init__(e)` follow this rule. -/
def listSource (fuel : Nat) (read : Expr → EvalM Value) (e : Expr) : EvalM Value := do
  let v ← read e
  if let .struct s fs := v then
    if let some t := rangeType? (.struct s) then
      let .finite r ← rangeProgression t fs | fail .outOfFuel
      return ← rangeList fuel r t.kind
  if v matches .view .. then return ← shownList v
  if let .listIter source size reverse := v then
    let .list es _ ← readRef source | fail .indexOutOfBounds
    let length := es.length
    if length < size then fail .indexOutOfBounds
    let values := if length == size then es else es.take size
    return .list (if reverse then .ofList values.toList.reverse else values) size
  pure v.fromIterable

end MojoGrimoire.Interp
