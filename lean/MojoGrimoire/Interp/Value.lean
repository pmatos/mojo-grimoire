import MojoGrimoire.Core.Program
import MojoGrimoire.Interp.Storage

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
of steps: a field of a struct, or an element of a list or an array.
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
  deriving DecidableEq, Repr

/-- A reference: a location, and the path to a part of its value. -/
structure Ref where
  loc : Nat
  path : List Step
  deriving DecidableEq, Repr

/-- What a pointer points to (#1822): the place of a value. -/
inductive PointerTarget where
  | place (ref : Ref)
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

/-- A list holds its elements narrowed, and counts those that are not
complete. A position with no element reads as `uninit`. -/
instance : Stored Value := { default := .uninit, settle := Value.narrow, hole := fun v => !v.initialized }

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

/-- The number that a value is, a literal narrowed to an `Int`. -/
def Value.number? : Value → Option Number
  | .num x => some x
  | v => v.toInt.map (.ofInt (.int .int))

/-- The part a path reaches. Descending through an absent value yields
`uninit`, so following an old reference into a moved list reports the
absent value even though its element path no longer exists. -/
def Value.get (v : Value) : List Step → Option Value
  | [] => some v
  | .field f :: rest => match v with
    | .struct _ fs => (fs.lookup f).bind (·.get rest)
    | .uninit => some .uninit
    | _ => Option.none
  | .listLength _ :: rest => match v with
    | .list es _ => (.int es.length : Value).get rest
    | .uninit => some .uninit
    | _ => Option.none
  | .elem i :: rest => match v with
    | .list es _ => es[i]?.bind (·.get rest)
    | .uninit => some .uninit
    | _ => Option.none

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
is such a part. -/
def Value.set (v : Value) (path : List Step) (w : Value) : Option Value :=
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
      let new ← old.set rest w
      pure (.struct s (fs.map fun (g, u) => if g == f then (g, new) else (g, u)))
    | _ => Option.none
  | .elem i :: rest => match v with
    | .list es cap => do
      let old ← es[i]?
      let new ← old.set rest w
      pure (.list (es.set i new) cap)
    | _ => Option.none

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
