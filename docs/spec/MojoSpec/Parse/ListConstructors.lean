import VersoManual
import MojoGrimoire.Parse.ListConstructors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The constructors of a list by keyword" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.listOfLiteral
*Rule: a list made of a literal.* In `List[T]([e₁, …, eₙ])` nothing is expected of the
literal: its elements convert to the type that $`e_1` has of its own, a literal
number that of a variable holding it. That type must be $`T`, so
`List[Float64]([1.5, 2])` is a list and `List[Float64]([1, 2.5])` is
`noMatchingInit`. `List([xs.copy(), [3]])` is a list of lists in the same way.
:::

:::readable MojoGrimoire.Parse.TyEnv.newList MojoGrimoire.Parse.heldInFill? MojoGrimoire.Parse.unfitParts MojoGrimoire.Parse.unfitBraces
*Rule: which constructor a call runs.* A call `List[T](…)` that gives an
argument by keyword gives all of them so, and their names choose the
constructor.

- `length` and `fill` stand together. `T` must be copyable, `length` an
  `Int`, and `fill` a $`T` or a value that converts to it. When no type is
  written, `T` is the type that a variable holding `fill` has. When `T` is written, braces given to
  `fill` are a call of an initializer of `T`, and `.name` a member of it; braces that no initializer
  takes fit no constructor. When no type is written, `{1, 2}` is a set, and braces with names fit none.
- `capacity` stands alone, with `T` written, and is an `Int`.
- So does `unsafe_uninit_length`. The elements hold no value yet, and `T` can be any type.
- Braces given to one of these three numbers are a call of `Int`: `length={2}` is `length=Int(2)`.
- `copy=xs` and `move=xs` are the constructors that every type has.
- `iterable=e` is the same as $`e` without its name.

The arguments are evaluated in the order of the text. A call that fits
none of these is `noMatchingInit`, once its arguments are typed. So is `List[T]([…])` with an
element that does not convert to `T`, before anything that is wrong in another element.
:::

:::readable MojoGrimoire.Parse.arrayKeywords MojoGrimoire.Parse.hasDefault MojoGrimoire.Parse.filledArray
*Rule: the constructors of an array.* In `Array[T, n](fill=v)`, `T` must be copyable, and `v` a $`T` or a
value that converts to it, or braces with the arguments of an initializer of `T`. `Array[T, n]()` needs a `T` that `T()` makes, and
`Array[T, n](fill_with=f)` a function from `Int` to `T`. The elements stand in no
call of their own, so `Array[Int, 2](1, 2)` is `noMatchingInit`. The type is always written. A name that no
constructor of an array has is `noMatchingInit`. `copy=a` and `move=a` are the
constructors that every type has, and the names of the others are outside the
subset.
:::

:::readable MojoGrimoire.Parse.defaultArray
*Rule: `Array[T, n]()` where `T` or `n` is a parameter.* When `T` is not
`Defaultable`, no constructor matches, `noMatchingInit`. Generic code in which
$`n` is not known yet is checked with a function that makes such an array
(`madeArraySource`).
:::

:::readable MojoGrimoire.Parse.filledElement
*Definition: the type of `fill`.* It is the type of the elements: $`T` of `List[T](length=…, fill=…)`, when
it is written, and of `Array[T, n](fill=…)`.
:::

:::readable MojoGrimoire.Parse.bindNewList
*Definition: which calls these are.* A call of `List`, with its type written
or not, is one of these unless the program gives the name `List` to
something of its own. A call of `List` with no written type on numbers, truth values or texts
only is `noMatchingInit`: `List("abc")` is no list of characters. So is a call on
several values that have no names, whatever they are.
:::

```pins
MojoGrimoire.Parse.defaultArray 14350221753083496373

MojoGrimoire.Parse.TyEnv.newList 1666379323402388189

MojoGrimoire.Parse.arrayKeywords 14202878205634616572

MojoGrimoire.Parse.filledArray 14606191744175297290

MojoGrimoire.Parse.filledElement 9489682299496288416

MojoGrimoire.Parse.unfitParts 11858076599691462465

MojoGrimoire.Parse.heldInFill? 1191381611212789511

MojoGrimoire.Parse.unfitBraces 15328158123247544362

MojoGrimoire.Parse.bindNewList 3106397535657194304

MojoGrimoire.Parse.hasDefault 9371755480997484217

MojoGrimoire.Parse.listOfLiteral 7538765212997567451
```
