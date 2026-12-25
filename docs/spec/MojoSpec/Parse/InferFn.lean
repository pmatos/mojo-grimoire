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
the first whose type converts to the function type expected.
A function that takes any number of arguments is a value of the struct that
stands for its type.
The name of a type, of an origin or of a module is a value of a type of its own.
The name of an overloaded function of the prelude, such as `range`, is a value only
where one type is expected, as that of an overloaded function of the program is.
`None`, which nothing can hide but a variable, is the value of its type.
:::

:::readable MojoGrimoire.Parse.passedName
*Rule: a name passed `mut` or `ref`.* It stays the place that it names, but for the name
that a loop gives to a view with no `var`: a `mut` parameter is given a view that may not
be changed, so `for v in s.split(): f(v)` is `immutablePlace` where `f` takes its view `mut`.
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

```pins
MojoGrimoire.Parse.passedName 16621399521760726696

MojoGrimoire.Parse.foreignType 13576433977547817031

MojoGrimoire.Parse.valueCall 7162431422065195953

MojoGrimoire.Parse.nameValue 14403480310793702398

MojoGrimoire.Parse.callableCall? 2007951969696746907
```
