import MojoGrimoire.Core.Syntax

/-!
The methods of an array that make a longer one of its elements, in Mojo (#2060).
Each element is built in its place in the new array: a copy with one copy, and
an element of the arrays that end with one move.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `a^.repeat[k]()` of an array of `n` elements, which gives one of `m`: `k - 1` copies of
all elements, in order, and then the elements themselves. -/
def repeatedArraySource (n m : Nat) : String := s!"
def F(var this: T) -> T1:
    var made = List[Element]()
    made.reserve({m})
    for _ in range({m / n - 1}):
        for i in range({n}):
            made._build(this[i].copy())
    for _ in range({n}):
        var element = this._takeFirst()
        made._build(element^)
    return made^._toArray{m}()
"

/-- `a^.concat(b^)` of arrays of `n` and `m` elements: those of `a` and then
those of `b`. -/
def joinedArraySource (n m : Nat) : String := s!"
def F(var this: T, var rhs: T1) -> T2:
    var made = List[Element]()
    made.reserve({n + m})
    for _ in range({n}):
        var element = this._takeFirst()
        made._build(element^)
    for _ in range({m}):
        var element = rhs._takeFirst()
        made._build(element^)
    return made^._toArray{n + m}()
"

/-- The text of the function `g` on arrays of the types `ts` that makes a longer
array. -/
def arraySource? (g : Name) (ts : List Ty) : Option String :=
  match g, ts with
  | "arrayRepeated", [.array _ n, .array _ m] => some (repeatedArraySource n m)
  | "arrayJoined", [.array _ n, .array _ m, _] => some (joinedArraySource n m)
  | _, _ => none

end MojoGrimoire.Parse
