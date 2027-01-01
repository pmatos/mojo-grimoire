import MojoGrimoire.Core.TypeLayout

/-!
Memory read at another type than that of the values in it (#1903).

A number is its bytes, the lowest first. So the bytes of the numbers that lie
at an address, written one after the other, give the numbers of another type.
A window says which bytes those are, and how to make a value of them.
-/

namespace MojoGrimoire.Core

/-- The bits of the number `x`, as a natural number. -/
def Number.bits (x : Number) : Nat :=
  match x.settled with
  | .int x => x.bits.toNat
  | .bool b => b.toNat
  | .float x => x.bits.toNat
  | .special x => x.bits.toNat
  | .literal _ => 0

/-- The number of the type `t` with the bits `n`, of which only those that the
type has count. -/
def Number.ofBits (t : NumTy) (n : Nat) : Number :=
  match t with
  | .int k => .int (.ofInt k n)
  | .bool => .bool (n % 2 == 1)
  | .float f => .float (.ofBits f n)
  | .special f => .special (.ofBits f n)

end MojoGrimoire.Core

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- Bytes of one number in memory: `count` of them, from its byte `skip`. The
number is of the type `ty`, and `path` leads to it by the names of fields and
the indices of elements. They are the bytes of the window from `at_`. -/
structure WindowPiece where
  path : List (Name ⊕ Nat)
  ty : Ty
  skip : Nat
  count : Nat
  at_ : Nat
  deriving DecidableEq, Repr

/-- A step that makes a value of the bytes of a window: a number of the type
`ty` of those from `at_`, a struct of the values made last, one for each of its
fields, an array of the last `count` values, or what an optional value holds, the last value, which is
missing where the number of 4 bytes from `niche` is -1 (#2509). -/
inductive WindowPart where
  | number (at_ : Nat) (ty : Ty)
  | struct (name : Name) (fields : List Name)
  | array (count : Nat)
  | held (niche : Nat)
  deriving DecidableEq, Repr

/-- The bytes from `offset` in a value, read as a value of the type `ty`: the
numbers they belong to, and the steps that make the value. It is `full` when
each byte belongs to a number. No number has the bytes between two fields. -/
structure Window where
  offset : Nat
  ty : Ty
  pieces : List WindowPiece
  parts : List WindowPart
  full : Bool
  deriving DecidableEq, Repr

/-- The number type of a value of the type `t`, a number or a `Bool`. -/
def numberType : Ty → NumTy
  | .num t => t
  | _ => .bool

/-- The `count` bytes of `bits` from the byte `skip`. -/
def bytesAt (bits skip count : Nat) : Nat := (bits >>> (8 * skip)) % 2 ^ (8 * count)

/-- The bits `old` with the `count` bytes from the byte `skip` replaced by
`new`. -/
def withBytes (old skip count new : Nat) : Nat :=
  old - (bytesAt old skip count <<< (8 * skip)) + (new <<< (8 * skip))

end MojoGrimoire.Interp
