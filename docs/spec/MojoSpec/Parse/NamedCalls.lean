import VersoManual
import MojoGrimoire.Parse.NamedCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Copies, and methods called by the name of a struct" =>

:::moduleDocs
:::

Most method calls depend on the types of the arguments as well as on the
receiver. These two depend on the receiver alone, up to the choice of an
overload.

:::readable MojoGrimoire.Parse.TyEnv.copyOf
*Definition: the copy of a place.* `p.copy()` calls the field `copy` of
$`p`'s struct when it has one, else the method `copy` that the struct
declares. Without either it is the copy of the value, whose type is that of
$`p`. A string has a `copy` of its own. A function and `None` have none, but in an
instance, where they stand for a type parameter that has one, `p.copy()` is their
value. The copy of a view is a view with the same origin.
:::

:::readable MojoGrimoire.Parse.TyEnv.namedMethodCall
*Definition: a method called by the name of its struct.* `S.m(r, …)` calls
the method $`m` of $`S` as a function, whose first argument is the receiver.
Its overloads are chosen as those of a function. Arguments left out take the
default values of the method's parameters. In `V[origin_of(a)].m(…)` the origins of the
struct are those that the call names.
:::

```pins
MojoGrimoire.Parse.TyEnv.copyOf 13564887433210944677

MojoGrimoire.Parse.TyEnv.namedMethodCall 6755932831920975580
```
