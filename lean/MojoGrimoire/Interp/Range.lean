import MojoGrimoire.Interp.Args

/-!
Constructing and advancing ranges (#239). A range is a register-passable
struct. Its fields can change independently after construction. A list
or loop takes a snapshot, while an explicit step updates the range itself.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- An integer argument of a range constructor or method, loaded after
the argument expressions have run. -/
def rangeInt : Arg → EvalM Int
  | .value v => asInt v
  | .temp r | .tempWith r _ _ => do asInt (← readRef r)
  | .place _ => stuck "range reads its Ints by value"

/-- The bounds of a call of `range`. -/
def rangeBounds (args : List Arg) : EvalM IntRange := do
  let some r := IntRange.ofArgs (← args.mapM rangeInt) | stuck "wrong number of bounds"
  pure r

/-- Construct the value of the selected overload. Only construction
clamps the end or replaces a zero stride with an empty progression. -/
def rangeValue (form : RangeForm) (r : IntRange) (idx : Int := 0) : Value :=
  let t := RangeType.mk form .int
  let values := match form with
    | .zero => [0, max 0 r.stop]
    | .sequential => [r.start, max r.start r.stop]
    | .strided => if r.step == 0 then [0, 0, 1, idx] else [r.start, r.stop, r.step, idx]
  .struct t.name (t.fields.zipWith (fun field n => (field.1, .int n)) values)

/-- Read one live range as a progression. A unit-step cursor stops on
equality. If a field write put the end behind the position, lift the
end by one modulus for the count, then wrap the emitted integers
(D-0032). A strided range instead uses ordered bounds and a nonzero
`idx` exhausts it. The fields retain the order of `RangeType.fields`. -/
def rangeProgression (t : RangeType) (fs : List (Name × Value)) : EvalM RangeProgression := do
  match t.form, fs with
  | .zero, [("curr", a), ("end", b)] | .sequential, [("start", a), ("end", b)] =>
    let start ← asInt a
    let stop ← asInt b
    return .finite (IntRange.unit .int start stop)
  | .strided, [("start", a), ("end", b), ("step", s), ("idx", i)] =>
    let start ← asInt a
    if (← asInt i) != 0 then return .finite ⟨start, start, 1⟩
    let stop ← asInt b
    let step ← asInt s
    return .strided .int start stop step
  | _, _ => stuck "invalid range fields"

/-- Both length spellings count from the live position in mathematical
integers (D-0008). A step written to zero reports zero even when a step
would repeat. Only an explicit query above Int.MAX remains outside the
subset pending the separate ruling on #239. -/
def rangeLength (t : RangeType) (fs : List (Name × Value)) : EvalM Value := do
  let .finite r ← rangeProgression t fs | return .int 0
  let n := r.length
  unless IntKind.int.bounds.fits n do throw (.outside "a range length above Int.MAX")
  pure (.int n)

/-- Read the live fields of an explicit range or a loop's private copy. -/
def readCursor (slot : Ref) : EvalM (RangeForm × RangeProgression) := do
  let .struct s fs ← readRef slot | stuck "invalid range cursor"
  let some t := rangeType? (.struct s) | stuck "expected a range"
  pure (t.form, ← rangeProgression t fs)

/-- Write the position, preserving every other field. -/
def writePosition (slot : Ref) (form : RangeForm) (pos : Int) : EvalM Unit := do
  let head := if form == .zero then "curr" else "start"
  writeRef ⟨slot.loc, slot.path ++ [.field head]⟩ (.int pos)

/-- Take a single element from the caller's range. Even the last step
adds the full stride, so a strided cursor can pass the end. Only a
strided cursor sets an exhaustion flag when the sum wraps. -/
def advanceRange (slot : Ref) : EvalM Value := do
  let (form, progression) ← readCursor slot
  match progression with
  | .repeating value => pure (.int value)
  | .finite r =>
    let some (next, setIdx) := r.advance? .int (.live form) | throw (.raised "StopIteration")
    writePosition slot form next
    if setIdx then
      writeRef ⟨slot.loc, slot.path ++ [.field "idx"]⟩ (.int 1)
    pure (.int r.start)

/-- Indexing starts at zero in the one-argument form, regardless of
the cursor. The index is already an `Int`, the element type here.
In the other forms it uses the start and the stride, even
when the exhaustion flag is set. The index need not lie within the
remaining length (#239). -/
def rangeIndex (t : RangeType) (fs : List (Name × Value)) (i : Int) : EvalM Value := do
  match t.form, fs with
  | .zero, _ => pure (.int i)
  | .sequential, ("start", a) :: _ => pure (.int (IntKind.int.rangeIndex i (← asInt a)))
  | .strided, ("start", a) :: _ :: ("step", s) :: _ =>
    pure (.int (IntKind.int.rangeIndex i (← asInt a) (some (← asInt s))))
  | _, _ => stuck "invalid range fields"

/-- A named range constructor, iterator, step, length, getter or destructor. Calling
the constructor through a value does not overwrite that value. The
receiver of the getter is read after evaluating its argument. -/
def rangeCall (t : RangeType) (r : Ref) (m : Name) (args : List Expr)
    (load : List Param → List Expr → EvalM (List Arg)) : EvalM Value := do
  let some sig := Check.rangeMethod t m args.length | stuck s!"unknown range method {m}"
  match m, ← load sig.params args with
  | "__init__", [a, b, s, idx] =>
    pure (rangeValue t.form (← rangeBounds [a, b, s]) (← rangeInt idx))
  | "__init__", vs => pure (rangeValue t.form (← rangeBounds vs))
  | "__iter__", [] => readRef r
  | "__next__", [] => advanceRange r
  | "__deinit__", [] => pure .none
  | "__len__", [] =>
    let .struct _ fs ← readRef r | stuck "expected a range"
    rangeLength t fs
  | "__getitem__", [i] =>
    let .struct _ fs ← readRef r | stuck "expected a range"
    rangeIndex t fs (← rangeInt i)
  | _, _ => stuck s!"bad range method call {m}"

/-- Build a list from one iterable, allocating for its length. A list
or array already holds its elements, while a range produces them from
the snapshot. Both `List[u](e)` and `xs.__init__(e)` follow this rule. -/
def listSource (fuel : Nat) (read : Expr → EvalM Value) (e : Expr) : EvalM Value := do
  let v ← read e
  if let .struct s fs := v then
    if let some t := rangeType? (.struct s) then
      let .finite r ← rangeProgression t fs | fail .outOfFuel
      return ← rangeList fuel r
  if let .listIter source size reverse := v then
    let .list es _ ← readRef source | fail .indexOutOfBounds
    let length := es.length
    if length < size then fail .indexOutOfBounds
    let values := if length == size then es else es.take size
    return .list (if reverse then values.reverse else values) size
  pure v.fromIterable

end MojoGrimoire.Interp
