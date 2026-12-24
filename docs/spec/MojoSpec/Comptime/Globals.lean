import VersoManual
import MojoGrimoire.Comptime.Globals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constants that are places: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.globalConstant MojoGrimoire.Comptime.constantMark MojoGrimoire.Comptime.callsGlobal
*Definition: a constant as a place.* `global_constant[c]()` is this function of
the library when the file imports it from `std.builtin.globals` and nothing
nearer has that name.
:::

:::readable MojoGrimoire.Comptime.globalCall MojoGrimoire.Comptime.constantView MojoGrimoire.Comptime.withPlaces
*Rule: the place of a constant.* The call gives a reference to a place that
holds the value `c`, which nothing can change:

```
from std.builtin.globals import global_constant

comptime primes: Array[Int, 4] = [2, 3, 5, 7]

def prime(i: Int) -> Int:
    return global_constant[primes]()[i]
```

The argument in brackets may have the name `value`. It is known at compile
time, so a variable there is `valueAsType`. A call without it, or with an
argument in parentheses, is an `arityMismatch`. A write through the reference is
an `immutablePlace`, and `var x = global_constant[c]()` copies the value, so it
needs a type that is copied implicitly.

*Note.* Here the place is a variable that is declared before the statement of
the call. So a function that returns the reference has no meaning here.
:::

:::readable MojoGrimoire.Comptime.takenByValue
*Rule: a value in a register.* A call takes a number by itself, and not its place. The same
holds for a tuple of such values. The place that the constant is for one of them is an
array with this one element.
:::

:::readable MojoGrimoire.Comptime.plainData MojoGrimoire.Comptime.plainValue
*Rule: plain data.* The value is made of numbers, `Bool`s and function values,
in arrays, tuples, `Optional`s and structs without a destructor. Another type,
such as `String` or `List[Int]`, is a `violatedConstraint` where the program
reaches the call. A type that cannot be copied is a `typeMismatch`.
:::

```pins
MojoGrimoire.Comptime.globalConstant 7158456097395568543

MojoGrimoire.Comptime.constantMark 5926309932689559897

MojoGrimoire.Comptime.callsGlobal 9448771074511869710

MojoGrimoire.Comptime.globalCall 10021627300636431328

MojoGrimoire.Comptime.constantView 12395203378721062918

MojoGrimoire.Comptime.withPlaces 15845179386341384606

MojoGrimoire.Comptime.plainData 18132047167380728429

MojoGrimoire.Comptime.plainValue 6877003322248306835

MojoGrimoire.Comptime.takenByValue 9994359390952527289
```
