import MojoGrimoire.Core.ForeignText
import MojoGrimoire.Interp.ForeignResult

/-!
`qsort` and `bsearch` of C, which call a function of the program to compare
elements in memory (#2086). C promises neither which elements they compare nor
where equal ones end up. Here they do what the pinned library does.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- Copies `count` elements of the type `t`, or of `size` bytes without one,
from the address `from_` to `to`. -/
def copyElements (t : Option Ty) (size to from_ count : Nat) : EvalM Unit := do
  match t with
  | none => writeMemory to (← readMemory from_ (size * count))
  | some t =>
    for k in List.range count do
      let v ← inspectRef (← placeAt t (from_ + k * size) (vacant := true))
      writeRef (← placeAt t (to + k * size) (vacant := true)) v

/-- Sorts the `count` elements of `size` bytes from `address` on, by merging:
the first half has `count / 2` of them, each half is sorted first, and an
element of the first half goes first when `compare` gives 0 or less. `buffer`
is memory for as many elements. `fuel` is at least `count`. -/
def sortElements (compare : Nat → Nat → EvalM Int) (copy : Nat → Nat → Nat → EvalM Unit) (size buffer : Nat) :
    Nat → Nat → Nat → EvalM Unit
  | 0, _, _ => pure ()
  | fuel + 1, address, count => do
    if count < 2 then return
    let first := count / 2
    let middle := address + first * size
    sortElements compare copy size buffer fuel address first
    sortElements compare copy size buffer fuel middle (count - first)
    let mut (i, j) := (0, 0)
    for k in List.range count do
      if i == first || j == count - first then break
      let (a, b) := (address + i * size, middle + j * size)
      if (← compare a b) ≤ 0 then
        copy (buffer + k * size) a 1
        i := i + 1
      else
        copy (buffer + k * size) b 1
        j := j + 1
    -- What is left of the second half is where it belongs.
    if i < first then copy (buffer + (i + j) * size) (address + i * size) (first - i)
    copy address buffer (first + j)

/-- `bsearch`: where the element is, among the `count` ones of `size` bytes
from `address` on, for which `compare` gives 0. -/
def searchElements (compare : Nat → EvalM Int) (size address : Nat) : Nat → Nat → Nat → EvalM Nat
  | 0, _, _ => pure 0
  | fuel + 1, low, high => do
    if low ≥ high then return 0
    let middle := (low + high) / 2
    let there := address + middle * size
    let order ← compare there
    if order < 0 then searchElements compare size address fuel low middle
    else if order > 0 then searchElements compare size address fuel (middle + 1) high
    else pure there

end MojoGrimoire.Interp
