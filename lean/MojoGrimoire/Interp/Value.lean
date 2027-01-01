import MojoGrimoire.Core.Program
import MojoGrimoire.Interp.Storage
import MojoGrimoire.Interp.Window

/-!
The values of the interpreter, and how a part of a value is read and
replaced.

A value is an `Int`, a number of another type, a `Bool`, a `String`,
a struct with its fields, a list with its elements and capacity, or a function of the program. An array is a list value too: its length is fixed by its type,
`Array[T, N]` holding `N` elements, which the checker ensures, so the
interpreter needs no value of its own for it. A location, or a part of
one, that holds no value holds `uninit`, or, when it is of a struct type
with fields, a blank: the struct with each field blank in turn. A blank
keeps the shape of the struct, so that its fields can be assigned one by
one. Cleanup of a slot skips its blank. A part of a value is named by a path
of steps: a field of a struct, or an element of a list or an array. The
last steps may lead through bytes read at another type (`Window`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- A step from a value to one of its parts: a field of a struct, or the
element at an index of a list or an array. -/
inductive Step where
  | field (name : Name)
  | elem (index : Nat)
  /-- Retain whether shortening can discard live elements through this alias. -/
  | listLength (trivial : Bool)
  /-- The value of another type that the bytes in a part make (#1903). -/
  | bytes (window : Window)
  deriving DecidableEq, Repr

/-- A reference: a location, and the path to a part of its value. -/
structure Ref where
  loc : Nat
  path : List Step
  deriving DecidableEq, Repr

/-- Whether the reference `r` leads through bytes read at another type. -/
def Ref.throughBytes (r : Ref) : Bool := r.path.any (· matches .bytes _)

/-- What a pointer points to (#1822): the place of a value, or an address,
when the pointer was made of a number (#1903). -/
inductive PointerTarget where
  | place (ref : Ref)
  | address (number : Nat)
  deriving DecidableEq, Repr

/-- The values. `none` is the result of a call that returns nothing, Mojo's
`None`. `uninit` marks a location, or a part of one, with no value: before
its first assignment, or after its value was moved out. `intLit` is an
integer literal expression, which Mojo computes at full precision and
narrows to an `Int` only when it becomes one (#433). `num` is a number of
any type but `Int` (`Value.ofNumber`, #1331). `fn f` is the function
`f` of the program as a value (#418). -/
inductive Value where
  | int (value : Int)
  | intLit (value : Int)
  | num (value : Number)
  | bool (value : Bool)
  | string (text : String)
  | struct (name : Name) (fields : List (Name × Value))
  | list (elems : Storage Value) (capacity : Nat)
  /-- A borrowed traversal retains the source location and its original
  length. A copy shares that location but owns its own snapshot. -/
  | listIter (origin : Ref) (length : Nat) (reverse : Bool)
  /-- A view of the `length` elements from `start` of the list or array at
  `origin`, which it does not hold (#1225). -/
  | view (origin : Ref) (start length : Nat)
  /-- A pointer to `target`, which it does not hold (#1822). -/
  | pointer (target : PointerTarget)
  | none
  | uninit
  | fn (name : Name)
  | error (message : String)

/-- The capacity after an operation that needs `needed` slots. When the
elements no longer fit, grow to twice the old capacity or to the required
size, whichever is larger. An explicit `reserve` instead asks for an
exact lower bound. -/
def grownCapacity (capacity needed : Nat) : Nat :=
  if needed ≤ capacity then capacity else max (2 * capacity) needed

mutual
/-- The value an integer literal becomes when it becomes a value of its
type: its exact value wrapped to 64 bits (`wrap`). A struct holds
the values inside it narrowed too, and a list narrows each element as it
takes it in (`Stored`). Any other value is itself. -/
def Value.narrow : Value → Value
  | .intLit n => .int (wrap n)
  | .struct s fs => .struct s (Value.narrowFields fs)
  | v => v

/-- The fields `fs`, each value narrowed (`Value.narrow`). -/
def Value.narrowFields : List (Name × Value) → List (Name × Value)
  | [] => []
  | (f, v) :: fs => (f, Value.narrow v) :: Value.narrowFields fs
end

mutual
/-- Whether every part of a value can be read. An empty list or a struct
with no fields is a complete value. A list counts its elements that are
not (`Storage.holes`). -/
def Value.initialized : Value → Bool
  | .uninit => false
  | .struct _ fs => Value.initializedFields fs
  | .list es _ => es.holes == 0
  | _ => true

/-- Whether every field holds a complete value. -/
def Value.initializedFields : List (Name × Value) → Bool
  | [] => true
  | (_, w) :: fs => w.initialized && Value.initializedFields fs
end

/-- What stands in memory for a number that only some bytes were written of. -/
def someBytes : Name := "$bytes"

/-- What stands for an element that was never given a value and whose end would
do something, such as that of a `String` (#1226). -/
def unsetName : Name := "$unset"

mutual
/-- Whether every part of the value `v` can be read or is one that a list was
told to leave without a value (#1226), which is no part that was taken away. -/
def Value.settled : Value → Bool
  | .uninit => false
  | .struct s fs => s == someBytes || s == unsetName || Value.settledFields fs
  | .list es _ => es.holes == 0
  | _ => true

/-- `Value.settled` of each of the fields `fs`. -/
def Value.settledFields : List (Name × Value) → Bool
  | [] => true
  | (_, w) :: fs => w.settled && Value.settledFields fs
end

/-- A list holds its elements narrowed, and counts those that are not
complete, but for the ones that it was told to leave without a value. A position
with no element reads as `uninit`. -/
instance : Stored Value :=
  { default := .uninit, settle := Value.narrow, hole := fun v => !(v.initialized || v.settled) }

/-- An element of a list is smaller than the storage that holds it. -/
theorem Value.sizeOf_elem {es : Storage Value} {v : Value} (h : v ∈ es.toList) :
    sizeOf v < sizeOf es :=
  Storage.sizeOf_lt_of_mem (by decide) h

/-- A fresh list from its elements, with no spare storage. An array uses
the same representation with its length as capacity (#909). -/
def Value.packed (es : List Value) : Value := .list (.ofList es) es.length

/-- A list built from an iterable allocates for its length. In contrast,
`xs.copy()` preserves the spare storage of `xs`. -/
def Value.fromIterable : Value → Value
  | .list es _ => .list es es.length
  | v => v

/-- The list of the elements `made`, in room for `size`, that a change of the
list of the elements `es` in room for `cap` gives. They stay in the buffer
unless the room changes (#1903). -/
def Value.refilled (es : Storage Value) (cap : Nat) (made : Storage Value) (size : Nat := cap) : Value :=
  .list { made with buffer := if size == cap then es.buffer else 0 } size

/-- The `Int` that an integer value is: an `Int` itself, or an integer
literal narrowed to an `Int` (`Value.narrow`).
-/
def Value.toInt : Value → Option Int
  | .int n => some n
  | .intLit n => some (wrap n)
  | _ => Option.none

/-- The value of a number, which is an `int` when its type is `Int`. -/
def Value.ofNumber : Number → Value
  | .int ⟨.int, bits⟩ => .int bits.toInt
  | x => .num x

/-- The integer `n` of the kind `k` as a value. -/
@[inline] def integerValue (k : IntKind) (n : Int) : Value :=
  if k == .int then .int n else .num (.int (.ofInt k n))

/-- The text of the address `n`, a machine word: its hexadecimal digits after `0x`. -/
def addressText (n : Int) : String := "0x" ++ String.ofList (Nat.toDigits 16 (n % 2 ^ 64).toNat)

/-- The number that a value is, a literal narrowed to an `Int`. -/
def Value.number? : Value → Option Number
  | .num x => some x
  | v => v.toInt.map (.ofInt (.int .int))

/-- The byte `i` of the UTF-8 of `text`, where a zero byte follows the last
one. -/
def textByte (text : String) (i : Nat) : Option Value :=
  let bytes := text.toUTF8
  if i < bytes.size then some (.num (.int (.ofInt .uint8 (bytes.get! i).toNat)))
  else if i == bytes.size then some (.num (.int (.ofInt .uint8 0))) else Option.none

/-- The text with its byte `i` replaced by `b`, unless that is no UTF-8. -/
def replaceByte (text : String) (i : Nat) (b : Value) : Option String := do
  let .num (.int n) := b | none
  let bytes := text.toUTF8
  guard (i < bytes.size)
  String.fromUTF8? (bytes.set! i n.toInt.toNat.toUInt8)

/-- The part a path reaches. Descending through an absent value yields
`uninit`, so following an old reference into a moved list reports the
absent value even though its element path no longer exists. What a window
makes of the bytes of a value is given by `through`. -/
def Value.follow (through : Value → Window → Option Value) (v : Value) : List Step → Option Value
  | [] => some v
  | .field f :: rest => match v with
    | .struct _ fs => (fs.lookup f).bind (·.follow through rest)
    | .uninit => some .uninit
    | _ => Option.none
  | .listLength _ :: rest => match v with
    | .list es _ => (.int es.length : Value).follow through rest
    | .uninit => some .uninit
    | _ => Option.none
  | .elem i :: rest => match v with
    | .list es _ => es[i]?.bind (·.follow through rest)
    | .string text => (textByte text i).bind (·.follow through rest)
    | .uninit => some .uninit
    | _ => Option.none
  | .bytes w :: rest => (through v w).bind (·.follow through rest)

/-- The path of the number that `piece` belongs to. -/
def WindowPiece.steps (piece : WindowPiece) : List Step :=
  piece.path.map fun
    | .inl f => .field f
    | .inr i => .elem i

/-- The bits of a number or a `Bool`. -/
def Value.bits? : Value → Option Nat
  | .bool b => some b.toNat
  | v => v.number?.map (·.bits)

/-- The number or `Bool` of the type `t` with the bits `n`. A byte that is
neither 0 nor 1 is no `Bool`. -/
def Value.ofBits (t : Ty) (n : Nat) : Option Value :=
  match t with
  | .num t => some (.ofNumber (.ofBits t n))
  | .bool => if n < 2 then some (.bool (n == 1)) else Option.none
  | _ => Option.none

/-- The size of a number or a `Bool` of the type `t`. -/
def numberSize (t : Ty) : Nat := (numberLayout (numberType t)).size

/-- The bytes of the number of the type `t` that `v` is, the lowest first. Those
that nothing was written to are missing (#1822). -/
def Value.heldBytes? (t : Ty) : Value → Option (List (Option Nat))
  | .uninit => some (List.replicate (numberSize t) Option.none)
  | .struct s fs => if s == someBytes then some (fs.map (·.2.bits?)) else Option.none
  | v => v.bits?.map fun n => (List.range (numberSize t)).map fun i => some (bytesAt n i 1)

/-- The number of the type `t` with the bytes `bytes`, or what stands for it
while some are missing. -/
def Value.ofBytes (t : Ty) (bytes : List (Option Nat)) : Option Value :=
  match bytes.mapM id with
  | some bytes => Value.ofBits t (bytes.foldr (fun b n => n * 256 + b) 0)
  | Option.none => some (.struct someBytes (bytes.map fun b =>
      ("", b.elim .uninit fun n => .num (.int (.ofInt .uint8 n)))))

/-- The value that the bytes in the window `w` of the value `v` make. There is
none when a byte belongs to no number, and nothing is written there yet when a
number lacks one of the bytes. An optional value is there once the number is that says
whether it is empty. -/
def Value.throughWindow (v : Value) (w : Window) : Option Value := do
  if !w.full then return .uninit
  let held ← w.pieces.mapM fun p => do
    let bytes ← (← v.follow (fun _ _ => Option.none) p.steps).heldBytes? p.ty
    pure ((bytes.drop p.skip).take p.count, p.at_)
  let whole := held.all (·.1.all (·.isSome))
  let missing := if whole then [] else held.flatMap fun (bytes, at_) =>
    bytes.zipIdx.filterMap fun (b, i) => if b.isNone then some (at_ + i) else Option.none
  let lacks (k size : Nat) : Bool := missing.any fun i => k ≤ i && i < k + size
  let niches := w.parts.filterMap fun | .held k => some k | _ => Option.none
  if !whole && (niches.isEmpty || niches.any (lacks · 4)) then return .uninit
  let bytes := held.foldl (init := 0) fun sum (bytes, at_) =>
    sum + bytes.foldr (fun b n => n * 256 + b.getD 0) 0 <<< (8 * at_)
  let made ← w.parts.foldlM (init := ([] : List Value)) fun done part => match part with
    | .number k t => do
      let size := (numberLayout (numberType t)).size
      if lacks k size then pure ((← Value.ofBytes t (List.replicate size Option.none)) :: done) else
      pure ((← Value.ofBits t (bytesAt bytes k size)) :: done)
    | .struct s fs => some (.struct s (fs.zip (done.take fs.length).reverse) :: done.drop fs.length)
    | .array n => some (.packed (done.take n).reverse :: done.drop n)
    | .held _ => some (.packed (done.take 1) :: done.drop 1)
  made.head?

/-- The part of `v` that `path` leads to. -/
def Value.get (v : Value) (path : List Step) : Option Value := v.follow Value.throughWindow path

mutual
/-- What is left of the value `v` once it is taken out of its location: the
blank of a struct with fields, and `uninit` for any other value. -/
def Value.blank : Value → Value
  | .struct s fs => if fs.isEmpty then .uninit else .struct s (Value.blankFields fs)
  | _ => .uninit

/-- The fields `fs`, each replaced by its blank. -/
def Value.blankFields : List (Name × Value) → List (Name × Value)
  | [] => []
  | (f, w) :: fs => (f, w.blank) :: Value.blankFields fs
end

mutual
/-- Whether the value `v` holds nothing: `uninit`, or a blank, a struct with
fields that each hold nothing. A struct with no fields holds itself. -/
def Value.empty : Value → Bool
  | .uninit => true
  | .struct _ fs => !fs.isEmpty && Value.emptyFields fs
  | _ => false

/-- Whether each of the fields `fs` holds nothing. -/
def Value.emptyFields : List (Name × Value) → Bool
  | [] => true
  | (_, w) :: fs => w.empty && Value.emptyFields fs
end

/-- The value `v` with the part that `path` names replaced by `w`, if there
is such a part. `through` changes the bytes that a window shows. -/
def Value.replace (through : Value → Window → List Step → Value → Option Value) (v : Value) (path : List Step)
    (w : Value) : Option Value :=
  match path with
  | [] => some w
  | [.listLength trivial] => match v with
    | .uninit => do
      -- Only the header field is initialized. Reading the whole list
      -- still requires its storage to be initialized as well.
      guard (w.toInt == some 0)
      pure (.packed [])
    | .list es cap => do
      -- A length that has ended leaves the list as it is.
      if w.empty then return v
      let n ← w.toInt
      let len := es.length
      if n == len then return v
      guard (0 ≤ n && n < len && (trivial || (es.drop n.toNat).toList.all Value.empty))
      pure (.list (es.take n.toNat) cap)
    | _ => Option.none
  | .listLength _ :: _ => Option.none
  | .field f :: rest => match v with
    | .struct s fs => do
      let old ← fs.lookup f
      let new ← old.replace through rest w
      pure (.struct s (fs.map fun (g, u) => if g == f then (g, new) else (g, u)))
    | _ => Option.none
  | .elem i :: rest => match v with
    | .list es cap => do
      let old ← es[i]?
      let new ← old.replace through rest w
      pure (.list (es.set i new) cap)
    | .string text => do
      guard rest.isEmpty
      pure (.string (← replaceByte text i w))
    | _ => Option.none
  | .bytes window :: rest => through v window rest w

/-- The bytes that the value `new` writes to the window `w`, and where the numbers start that it has no value for. An
optional value that holds nothing has only the number -1 that says so, and what it writes to the rest is not defined. -/
def Window.written (w : Window) (new : Value) : Option (Nat × List Nat) := do
  let (bytes, _, missing, _) ← w.parts.foldrM (init := (0, [], [], [new])) fun part (sum, empty, missing, left) =>
    match part, left with
    | .number k _, x :: left => match x.bits? with
      | some n => some (sum + n <<< (8 * k), empty, missing, left)
      | Option.none => if x.initialized then Option.none else some (sum, empty, if empty.contains k then missing else k :: missing, left)
    | .struct _ fs, .uninit :: left => some (sum, empty, missing, fs.map (fun _ => .uninit) ++ left)
    | .struct .., .struct _ fs :: left => some (sum, empty, missing, (fs.map (·.2)).reverse ++ left)
    | .array n, .uninit :: left => some (sum, empty, missing, List.replicate n .uninit ++ left)
    | .array _, .list es _ :: left => some (sum, empty, missing, es.toList.reverse ++ left)
    | .held k, .list es _ :: left =>
      if es.isEmpty then some (sum + (2 ^ 32 - 1) <<< (8 * k), k :: empty, missing, .uninit :: left)
      else some (sum, empty, missing, es.elem 0 :: left)
    | _, _ => Option.none
  return (bytes, missing)

/-- The value `v` once the value `new` is written to the bytes that the window
`w` shows. Those of no number are not kept, and taking a number away changes no
byte. -/
def Value.writeWindow (v : Value) (w : Window) (new : Value) : Option Value := do
  if new.empty then return v
  let (bytes, missing) ← w.written new
  w.pieces.foldlM (init := v) fun v p => do
    -- The number of the window that the piece is a part of is the last one that starts before it.
    let number := (w.parts.filterMap fun | .number k _ => if k ≤ p.at_ then some k else Option.none | _ => Option.none).foldl max 0
    let lost := missing.contains number
    let part := bytesAt bytes p.at_ p.count
    let made ← if !lost && p.count == numberSize p.ty then Value.ofBits p.ty part else do
      let old ← (← v.follow (fun _ _ => Option.none) p.steps).heldBytes? p.ty
      Value.ofBytes p.ty (old.zipIdx.map fun (b, i) =>
        if p.skip ≤ i && i < p.skip + p.count then (if lost then Option.none else some (bytesAt part (i - p.skip) 1)) else b)
    v.replace (fun _ _ _ _ => Option.none) p.steps made

/-- The value `v` with the part that `path` names replaced by `w`, if there
is such a part. A part of what a window shows is replaced in the value that
its bytes make. Taking such a part away changes no byte. -/
def Value.set (v : Value) (path : List Step) (w : Value) : Option Value :=
  v.replace (path := path) (w := w) fun v window rest w => do
    if rest.isEmpty || w.empty then return ← v.writeWindow window w
    v.writeWindow window (← (← v.throughWindow window).replace (fun _ _ _ _ => Option.none) rest w)

/-- How `print` writes a value: an integer in decimal, a `Bool` as `True` or
`False`, a `String` as its text, and a list or an array as its elements between brackets,
separated by `, `. -/
def Value.show : Value → String
  | .string text | .error text => text
  | .int n => toString n
  | .intLit n => toString (wrap n)
  | .num x => x.show?.getD "<value>"
  | .bool true => "True"
  | .bool false => "False"
  | .list es _ => "[" ++ ", ".intercalate (es.toList.attach.map fun ⟨v, _⟩ => v.show) ++ "]"
  | _ => "<value>"
decreasing_by simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem ‹_›; omega

end MojoGrimoire.Interp
