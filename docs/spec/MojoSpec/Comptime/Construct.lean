import VersoManual
import MojoGrimoire.Comptime.Construct
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constructing values with a choice of initializers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.initOpen MojoGrimoire.Comptime.constructed
*Rule: the choice of an initializer.* An initializer may have parameters in brackets of
its own: `def __init__[T: Writable](out self, x: T)`. A call of the struct chooses
among all its initializers, and the one that `@fieldwise_init` gives, as a call of
a function chooses among its declarations (`chosenRival`). For `S()` the initializer
that `Defaultable` derives takes part too, when none without brackets takes no arguments. `S.__init__[Int](3)` gives values
in brackets. Whatever makes the call unfit, such as a missing argument, a bound that
a type lacks or a claim that does not hold, it is `noMatchingInit`. `S(copy=x)`
copies `x` when no initializer has a parameter of this name. A literal type has one value.
:::

:::readable MojoGrimoire.Comptime.memberMade?
*Rule: constructing a member of a library type.* A member of a library type that is a
type is constructed as that type is: `List[Int].T(4)` is `Int(4)`.
:::

:::readable MojoGrimoire.Comptime.neverCopied?
*Rule: a copy that never runs.* In a branch whose condition is false for all values of the
parameters, `.copy()` of a list, a tuple or another type of the library is valid
whatever its elements are.
:::

:::readable MojoGrimoire.Comptime.callOf
*Rule: calling a constant.* A constant that holds a type creates a value where
it is called. An array's type is constructed by its own constructors, which take no
elements by position. A pointer's type takes an address, given by name. A constant that
holds a function calls it. A call passes the variables that the closures among
its arguments refer to. Any other value is
called as a value of the running program is: a type with no `__call__` is
`missingMethod`, after the errors of the arguments. Such a value is not made for
the call, so a list is no `notMaterializable` here.
:::

:::readable MojoGrimoire.Comptime.structScope MojoGrimoire.Comptime.givenInits MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. An error in the brackets themselves, such as one
value too many or one of another type, comes before any error of the arguments. When none fits, it is
`noMatchingInit`, and without brackets so is a call of a struct whose claim does not
hold. Brackets after a struct without parameters are `arityMismatch`. The initializer that `Defaultable` derives, under a condition or not, is tried
last, for a construction without arguments, and so are those of `Box(copy=b)` and
`Box(move=b^)`, which take the parameters from `b`. The initializers of that instance then compete as above.
:::

```pins
MojoGrimoire.Comptime.initOpen 7907256820679140002

MojoGrimoire.Comptime.constructed 14856841242421941245

MojoGrimoire.Comptime.callOf 10595733176722128751

MojoGrimoire.Comptime.structScope 4262812064832458511

MojoGrimoire.Comptime.givenInits 7576949656544247563

MojoGrimoire.Comptime.constructOpen 3447529569408550608

MojoGrimoire.Comptime.memberMade? 16275778397843832078

MojoGrimoire.Comptime.neverCopied? 12247953498718505621
```
