import VersoManual
import MojoGrimoire.Parse.InferFn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inference of function values: readable blocks" =>

:::moduleDocs
:::

Where a function of the program is a value, and what a call of a value
calls.

:::readable MojoGrimoire.Parse.nameValue
*Definition: a name read as a value.* A name that a variable in scope
holds is that variable. The name of a function of the program that no
variable in scope hides, written with no call, is the function as a
value, of its function type. When several functions have the name, it is
the one whose type converts to the function type expected. Two such are `ambiguousCall`.
A function that takes any number of arguments, or that returns a reference, is
a value of the struct that stands for its type. One with a `ref` parameter is so only where that struct is
expected.
The name of a type, of an origin or of a module is a value of a type of its own, and `Self`
is the name of the type of `self`. A name of the prelude that stands for several
functions, as `len` does, is like one of the program that does. `g[A, B]`, for a
generic function `g`, is its instance as a value (`instanceValue?`).
`None`, which nothing can hide but a variable, is the value of its type.
:::

:::readable MojoGrimoire.Parse.passedName
*Rule: a name passed `mut` or `ref`.* It stays the place that it names, but for the name
that a loop gives to a view with no `var`: a `mut` parameter is given a view that may not
be changed, so `for v in s.split(): f(v)` is `immutablePlace` where `f` takes its view `mut`.
:::

:::readable MojoGrimoire.Parse.writtenTypeValue
*Definition: a type with parameters as a value.* `List[Int]` alone, with no call
after it, is the value of the name of that type, of a type of its own. It can be compared, `List[Int] ==
List[Int]`, or left unused, and no variable can hold it. An error in its brackets
comes first.
:::

:::readable MojoGrimoire.Parse.foreignType
*Definition: the type of a C function.* A C function has no declaration in the
program. Its parameters at a call are the arguments of that call, each `read`,
and its result has the type that the call names.
:::

:::readable MojoGrimoire.Parse.valueCall MojoGrimoire.Parse.callableCall?
*Definition: what a call of a value calls.* A call of a value of a
function type takes the parameters of that type and gives its result. A
value of a struct that declares `__call__` calls that method, with the
value as its receiver. `max[T](…)` and `min[T](…)` call a function of the
prelude. The call of a value of any other type has no type.
A call through a name, a field or `print` is the call of a value only when
the value has a function type or declares `__call__`.
:::

:::readable MojoGrimoire.Parse.overloadMark MojoGrimoire.Parse.overloadMaker?
*Rule: one of several functions as a value.* The expected type chooses the function whose type is this one or
converts to it.
:::

:::readable MojoGrimoire.Parse.TyEnv.sameElement
A variable that is declared with an element that is a function refers to the same function, and one declared with
an element that is an index has the type of that element.
:::

:::readable MojoGrimoire.Parse.TyEnv.holdsIndex MojoGrimoire.Parse.heldIndex MojoGrimoire.Parse.TyEnv.storedHeld
*Rule: the variable of a loop over indices.* It has a type of its own that holds an index of
`__mlir_type.index`. It converts to nothing and nothing converts to it, and only the value of
another such variable can be stored in it.
:::

```pins
MojoGrimoire.Parse.passedName 1804236771214211553

MojoGrimoire.Parse.foreignType 13576433977547817031

MojoGrimoire.Parse.valueCall 7162431422065195953

MojoGrimoire.Parse.nameValue 10620938153285630591

MojoGrimoire.Parse.callableCall? 2007951969696746907

MojoGrimoire.Parse.writtenTypeValue 6683517379920704078

MojoGrimoire.Parse.overloadMark 16775179580100075255

MojoGrimoire.Parse.overloadMaker? 3777307685789156408

MojoGrimoire.Parse.TyEnv.sameElement 1966108384589913811

MojoGrimoire.Parse.TyEnv.holdsIndex 14988742094404787247

MojoGrimoire.Parse.heldIndex 17370444727709581835

MojoGrimoire.Parse.TyEnv.storedHeld 253515686443658151
```
