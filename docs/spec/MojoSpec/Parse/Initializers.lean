import VersoManual
import MojoGrimoire.Parse.Initializers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The initializers of a struct" =>

:::moduleDocs
:::

A struct may declare several initializers, and a construction runs one of
them.

:::readable MojoGrimoire.Parse.renameInits MojoGrimoire.Parse.withInits
*Definition: the names of initializers.* The last `__init__` that a struct
`S` declares is the one that `S(…)` names. Each one before it stands under a
name of its own. All are checked in the order of the file, before any member
that follows the first of them.
:::

:::readable MojoGrimoire.Parse.initCopy MojoGrimoire.Parse.keysNumber
*Definition: the names of copies.* An initializer with `*xs` has a copy for each
number of arguments in use, and one with `**k` a copy for each list of names, which stands
for a number. The names of the copies follow those of the
initializers that the struct declares.
:::

:::readable MojoGrimoire.Parse.initCandidates
*Rule for construction.* A call of the struct name chooses among the
initializers as a call of an overloaded function chooses among its
declarations, by the parameters after `out self`. A distinct initializer from
`@fieldwise_init` takes part after the written ones. It takes one parameter
for each field in order, `imm` for types passed by value and `var` for the
others. All give the same struct type, and one that sets the origins of the struct from its arguments does so in
any of them. The hidden initializer of an `enum`
or a `union`, which takes the number of the case, takes no part. A tie is an ambiguous call of
`__init__`. For example, with an `Int` field and an explicit `ref Int`
parameter, an `Int` variable selects the synthesized initializer. With a
`List[Int]` field and a `ref List[Int]` parameter, a list variable selects
the explicit initializer and a transfer selects the synthesized one.
:::

:::readable MojoGrimoire.Parse.derivesInit MojoGrimoire.Parse.underivedInit?
*Definition: who gets an initializer from `Defaultable`.* A struct of the
program that conforms to `Defaultable`, declares no initializer without
parameters, and has none from `@fieldwise_init` either, as one without fields
does. When the type of one of its fields is not `Defaultable`, nothing can make
that field, and the construction $`S()` is an error, `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.Conversion MojoGrimoire.Parse.conversionBy? MojoGrimoire.Parse.conversionsOf MojoGrimoire.Parse.convertedArg MojoGrimoire.Parse.constantArg MojoGrimoire.Parse.bestConversion? MojoGrimoire.Parse.ambiguousConversion?
*Rule: the choice among initializers that convert.* Several initializers of a struct declared `@implicit` may take the type of the
value as their first parameter, with default values for the others, or with `*xs` or `**k`, which then take nothing more.
A `*xs` that is the first parameter takes the value. The one that converts is the one that a construction
from the value would run, were there no others: a variable goes to a read parameter rather
than to a `var` one, and a new value or a transfer to the `var` one. When two fit equally well, a variable
with a type, an element of a list and the result of a function are `ambiguousCall`. An argument is not converted then, and is
`typeMismatch`.
:::

:::readable MojoGrimoire.Parse.literalInit? MojoGrimoire.Parse.implicitInit? MojoGrimoire.Parse.converted? MojoGrimoire.Parse.textArg MojoGrimoire.Parse.namesHolder MojoGrimoire.Parse.unconverted?
*Rule: the initializer that converts.* A value of the type `T` converts to
the struct `S` when an initializer of `S` declared `@implicit` takes a
parameter of the type `T` itself (`bestConversion?`), or else by one with parameters in brackets (`openConversion?`),
and nothing else then. A literal goes
first to an initializer that takes the type of its literals (`literalConversion?`), in
whatever order the initializers are declared. Otherwise it has its
default type here, so `1` converts through an `Int` and not through a
`Float64`. The conversion of `e` is the construction `S(e)`, with the default
values of any other parameter. A transfer `e` that the parameter only borrows
moves nothing. Any value that can be written converts to the library's `Error`,
which takes its text. A `SIMDLength` converts to a number type and to a vector.
Some conversions of functions are chosen in this way and are then an error (`unconverted?`).
A variant holds a value only of exactly one of its types. A value of any other
type is an error of the instance (`otherType`). The name of a type converts to
no struct. A literal that is the name of a calling convention converts to that
`CallingConvention`, and no other text does (`conventionValue?`). A list of indices converts a
tuple and a list literal (`indexListFrom`). A function whose result is a reference converts to a type with
another result only where its name stands: a variable that holds it is `typeMismatch` there. The same
holds where the initializer has parameters in brackets, whatever the function returns.
:::

```pins
MojoGrimoire.Parse.literalInit? 10407561224019597216

MojoGrimoire.Parse.renameInits 5730559540645086259

MojoGrimoire.Parse.withInits 8509172062395326244

MojoGrimoire.Parse.initCandidates 11993163554099403773

MojoGrimoire.Parse.derivesInit 7093665985431544500

MojoGrimoire.Parse.underivedInit? 1346913432449720867

MojoGrimoire.Parse.implicitInit? 2351808810145188041

MojoGrimoire.Parse.converted? 10609932554347234816

MojoGrimoire.Parse.textArg 5409782508753643892

MojoGrimoire.Parse.initCopy 8046195105342403489

MojoGrimoire.Parse.keysNumber 13007446537995749286

MojoGrimoire.Parse.namesHolder 10026421973152755256

MojoGrimoire.Parse.Conversion 4237031614462283946

MojoGrimoire.Parse.conversionBy? 8205059946927806938

MojoGrimoire.Parse.conversionsOf 12907610711397584736

MojoGrimoire.Parse.convertedArg 12145131554851711160

MojoGrimoire.Parse.constantArg 17120495392814793013

MojoGrimoire.Parse.bestConversion? 13858267332736073767

MojoGrimoire.Parse.ambiguousConversion? 8778966799202438846

MojoGrimoire.Parse.unconverted? 11415697013877663558
```
