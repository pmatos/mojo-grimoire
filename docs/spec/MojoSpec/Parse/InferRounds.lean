import VersoManual
import MojoGrimoire.Parse.InferRounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations that a body needs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.pickDecl? MojoGrimoire.Parse.functionDecl? MojoGrimoire.Parse.declarePick
*Definition: the choice between two places of a type.* For each type `T` of
the arms of a conditional that is a reference, a program declares

```
def $pick[T](c: Bool, ref a: T, ref b: T) -> ref [a, b] T:
    if c:
        return a
    else:
        return b
```

The parameters of `$view[T]` are `read` ones instead, so what it returns
cannot change. A function of the prelude is declared in the same way, for the
types of the arguments of each call, and so is `repr`.
:::

:::readable MojoGrimoire.Parse.inferRounds MojoGrimoire.Parse.roundLimit
*Definition: the declarations that a program needs.* The types of tuples and
the choices of places that a program uses follow from the types of its
expressions, and the type of an expression can depend on such a declaration,
through a variable or the result of a function. So they are found in rounds,
until no new one appears. A program that needs more than 64 rounds is
outside this definition.
:::

```pins

MojoGrimoire.Parse.pickDecl? 3282122261680140395

MojoGrimoire.Parse.declarePick 17597068226516618356

MojoGrimoire.Parse.inferRounds 13222999660738620418

MojoGrimoire.Parse.roundLimit 343848799940353595

MojoGrimoire.Parse.functionDecl? 11217564528002923782
```
