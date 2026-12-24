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

/-- `List[T](move=ys^)`: the list itself. -/
def movedSource : String := "
def F(var move: List[T]) -> List[T]:
    return move^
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

/-- `xs^.deinit_with(f)`: `f` called with each element, the first one first,
whose parameter takes it when `owned` holds and borrows it otherwise. -/
def eachSource (owned : Bool) : String := s!"
def F(var this: List[T], deinit_func: def({if owned then "var " else ""}T) thin -> None):
    while len(this) > 0:
        deinit_func(this._takeFirst())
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
  | "listMoved" => some movedSource
  | "listSum" => some sumSource
  | "listAdd" => some addSource
  | "listProduct" => some productSource
  | "listRepeat" => some repeatSource
  | "listFind" => some (findSource n)
  | "listEach" => some (eachSource true)
  | "listEachRead" => some (eachSource false)
  | _ => none

end MojoGrimoire.Parse
