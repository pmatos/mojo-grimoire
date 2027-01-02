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
cannot change. A name of a pattern that may not change its part refers to
it through `$fixed[T]`, a function that gives a reference to its one argument
through which that may not change. A function of the prelude is declared in the same way, for the
types of the arguments of each call, with an origin parameter in the place of each origin in these types, and so are `repr`, `alloc`, `dealloc` and
the function that stands for a method that is used as a value.
In a copy of a generic function with `*xs`, those types can be ones that only the
inferred program has. The type of the name of a type is declared where a program first uses such a value.
:::

:::readable MojoGrimoire.Parse.givenViews MojoGrimoire.Parse.originDecl?
*Definition: a function on lists whose elements name origins.* Where the elements of a list are
views of a text or pointers, the function for `+`, `*` or a constructor of the list has a
parameter for each origin that their type names, as in
```
def F[held0: ImmOrigin](this: List[StringSpan[held0]], ...)
```
where `held0` stands for a name that no program can write. So both lists of a sum show the same text, and so does the result. `repr` of a value that holds a pointer
or a t-string takes the origins in the same way, and so do `swap` of two values that hold pointers and the search for a
value in a tuple with views or pointers.
:::

:::readable MojoGrimoire.Parse.inferRounds MojoGrimoire.Parse.declarePicks MojoGrimoire.Parse.declareTypes MojoGrimoire.Parse.roundLimit
*Definition: the declarations that a program needs.* The types of tuples and
the choices of places that a program uses follow from the types of its
expressions, and the type of an expression can depend on such a declaration,
through a variable or the result of a function. So they are found in rounds,
until no new one appears. Then each loop with an `else` block takes the form of a
loop that ends by `break` alone. A program that needs more than 64 rounds is
outside this definition.
:::

```pins
MojoGrimoire.Parse.pickDecl? 16918548145124846405

MojoGrimoire.Parse.declarePick 1908823316880417235

MojoGrimoire.Parse.declarePicks 6223229431172936228

MojoGrimoire.Parse.inferRounds 12449241959861831182

MojoGrimoire.Parse.roundLimit 12020025228485234982

MojoGrimoire.Parse.functionDecl? 3161729225729950328

MojoGrimoire.Parse.declareTypes 16284161906289490473

MojoGrimoire.Parse.givenViews 11396552564161253512

MojoGrimoire.Parse.originDecl? 13043729168401524429
```
