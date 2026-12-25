import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Types

/-!
The text of the constructors, operators and methods of a list that are made
of its other methods (#1891), in the language itself.

Each one is a function, `F` standing for its name and `T` for the type of
the elements, so a program sees the copies, moves and deaths that the text
writes out.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `List[T](length=n, fill=v)`: `n` copies of a borrowed value. -/
def filledSource : String := "
def F(length: Int, fill: T) -> List[T]:
    var made = List[T]()
    made.resize(length, fill)
    return made^
"

/-- `List[T](capacity=n)`: an empty list with room for `n` elements. -/
def reservedSource : String := "
def F(capacity: Int) -> List[T]:
    var made = List[T]()
    made.reserve(capacity)
    return made^
"

/-- `List[T](unsafe_uninit_length=n)`: `n` elements that hold no value yet (#1226). -/
def unsetSource : String := "
def F(unsafe_uninit_length: Int) -> List[T]:
    var made = List[T]()
    made.resize(unsafe_uninit_length=unsafe_uninit_length)
    return made^
"

/-- `xs + ys`: a copy of the first list, which the elements of the second
extend. -/
def sumSource : String := "
def F(this: List[T], var other: List[T]) -> List[T]:
    var made = this.copy()
    made.extend(other^)
    return made^
"

/-- `xs += ys`: the elements of the second list extend the first. -/
def addSource : String := "
def F(mut this: List[T], var other: List[T]):
    this.extend(other^)
"

/-- What repeats the elements of the list `made` until it holds them `x`
times, from a copy of it. -/
def repeating (made : String) : String := s!"
    var held = {made}.copy()
    {made}.reserve(x * len(held))
    for _ in range(x - 1):
        {made}.extend(Span(held))
"

/-- `xs * x`: a new list of the elements repeated. -/
def productSource : String := "
def F(this: List[T], x: Int) -> List[T]:
    if x <= 0:
        return List[T]()
    var made = this.copy()" ++ repeating "made" ++ "    return made^
"

/-- `xs *= x`: the list with its elements repeated. -/
def repeatSource : String := "
def F(mut this: List[T], x: Int):
    if x <= 0:
        this.clear()
        return" ++ repeating "this"

/-- `xs.try_index(v)` with `n` bounds: the index that `index` finds, or
`None`. -/
def findSource (n : Nat) : String :=
  let bounds := ["start", "stop"].take n
  let params := String.join (bounds.map (s!", {·}: Int"))
  s!"def F(this: List[T], value: T{params}) -> Optional[Int]:
    try:
        return this.index({", ".intercalate ("value" :: bounds)})
    except:
        return None
"

/-- The parameters of a comparison of two values of the type `t`, the one whose
operator is asked second where `reflected` holds. -/
def compared (t : String) (reflected : Bool) : String :=
  if reflected then s!"other: {t}, this: {t}" else s!"this: {t}, other: {t}"

/-- `xs == ys`: a list equals itself, whatever its elements say. Otherwise two
lists are equal when they hold as many elements and no element differs from the
other's by `!=`, up to the first that does. Where `reflected` holds, the second
operand is the one whose `!=` is asked. -/
def equalSource (reflected : Bool) : String := s!"
def F({compared "List[T]" reflected}) -> Bool:
    if len(this) != len(other):
        return False
    if len(this) == 0 or Pointer(to=this[0]) == Pointer(to=other[0]):
        return True
    for i in range(len(this)):
        if this[i] != other[i]:
            return False
    return True
"

/-- `xs == ys` of two arrays: no element differs from the other's by `!=`, up to
the first that does, the operands as in `equalSource`. -/
def equalArraySource (reflected : Bool) : String := s!"
def F({compared "T" reflected}) -> Bool:
    for i in range(len(this)):
        if this[i] != other[i]:
            return False
    return True
"

/-- Whether the array `this` comes before `other`, `same` being the answer for
two of which none does: the first two elements of which one is less than the
other by `<` decide. The operands are as in `equalSource`. -/
def beforeArraySource (reflected : Bool) : String := s!"
def F({compared "T" reflected}, same: Bool) -> Bool:
    for i in range(len(this)):
        if this[i] < other[i]:
            return True
        if other[i] < this[i]:
            return False
    return same
"

/-- `xs^.deinit_with(f)`: `f` called with each element, the first one first,
whose parameter takes it when `owned` holds and borrows it otherwise. -/
def eachSource (owned : Bool) : String := s!"
def F(var this: List[T], deinit_func: def({if owned then "var " else ""}T) thin -> None):
    while len(this) > 0:
        deinit_func(this._takeFirst())
"

/-- The variables that a closure refers to, from the types `ts` that `listEachClosure` has for them:
for each `Bool` if the closure may change it and `None` otherwise, a type with the name of the
closure's parameter, and the type of the variable. -/
def heldVars : List Ty → List (Bool × Name × Ty)
  | changed :: .struct x :: t :: ts => (changed == .bool, x, t) :: heldVars ts
  | _ => []

/-- `xs^.deinit_with(f)` with a closure `f` of the type `M` (`eachSource`), whose call also
takes the variables `held` that it refers to, by name (`heldVars`). -/
def eachClosureSource (held : List (Bool × Name × Ty)) : String :=
  let params := held.zipIdx.map fun ((changed, x, _), i) => s!", {if changed then "mut " else ""}{x}: Held{i}"
  let args := held.map fun (_, x, _) => s!", {x}={x}"
  s!"
def F(var this: List[T], deinit_func: M{String.join params}):
    while len(this) > 0:
        deinit_func.__call__(this._takeFirst(){String.join args})
"

/-- `List(xs)` of an optional value, when `gives` holds, or of a dictionary or a set
(#1891): one iterator says how many elements there are, and a loop over another one
gives them. The loop makes a copy of an element that the iterator only refers to,
and each is moved twice more on its way into the list, whose type has `M`. -/
def walkedSource (gives : Bool) : String :=
  let (hint, one, first) := if gives then ("_iter(this)._least()", "var each", "")
    else ("len(this)", "held", "        var each = held.copy()\n")
  s!"
def F(this: T) -> List[M]:
    var made = List[M]()
    made.reserve({hint})
    for {one} in this:
{first}        var taken = each^
        var kept = taken^
        made.append(kept^)
    return made^
"

/-- `a^.deinit_with(f)` of an array of `n` elements (`eachSource`). -/
def eachArraySource (owned : Bool) (n : Nat) : String := s!"
def F(var this: T, deinit_func: def({if owned then "var " else ""}Element) thin -> None):
    for _ in range({n}):
        deinit_func(this._takeFirst())
"

/-- `Array[E, n](fill=v)`: `n` copies of a borrowed value, side by side. -/
def filledArraySource (n : Nat) : String := s!"
def F(fill: Element) -> T:
    var made = List[Element]()
    made.resize({n}, fill)
    return made^._toArray{n}()
"

/-- The array `Array[E, n]()` in generic code, where `n` is a number that no
program has (`unknownLength`): it is checked, and never run. -/
def madeArraySource (n : Nat) : String := s!"
def F() -> T:
    var made = List[Element]()
    for i in range({n}):
        made.append(Element())
    return made^._toArray{n}()
"

/-- `Array[E, n]()` and `Array[E, n](fill_with=f)` (#2060): `n` elements, each
built in its place in turn by `one`, which may name the parameters `params` and
the index `i`. -/
def builtArraySource (n : Nat) (params one : String) : String := s!"
def F({params}) -> T:
    var made = List[Element]()
    made.reserve({n})
    for i in range({n}):
        made._build({one})
    return made^._toArray{n}()
"

/-- The text of the function `g` on lists, one of `listFunctions`, with `n`
arguments more than it needs. -/
def listSource (g : Name) (n : Nat) : Option String :=
  match g with
  | "listFilled" => some filledSource
  | "listReserved" => some reservedSource
  | "listUnset" => some unsetSource
  | "listSum" => some sumSource
  | "listAdd" => some addSource
  | "listProduct" => some productSource
  | "listRepeat" => some repeatSource
  | "listFind" => some (findSource n)
  | "listEqual" => some (equalSource false)
  | "listEqualReflected" => some (equalSource true)
  | "arrayEqual" => some (equalArraySource false)
  | "arrayEqualReflected" => some (equalArraySource true)
  | "arrayBefore" => some (beforeArraySource false)
  | "arrayBeforeReflected" => some (beforeArraySource true)
  | "listEach" => some (eachSource true)
  | "listEachRead" => some (eachSource false)
  | _ => none

end MojoGrimoire.Parse
