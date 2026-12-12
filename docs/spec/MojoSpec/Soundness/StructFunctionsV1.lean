import VersoManual
import MojoGrimoire.Soundness.StructFunctionsV1
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Forwarding borrows and calling initializers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.constructorCall MojoGrimoire.Soundness.StructFunctions.v1.parameters MojoGrimoire.Soundness.StructFunctions.v1.constructorCall_of_fieldwise MojoGrimoire.Soundness.StructFunctions.v1.constructorCall_ops
A construction names a struct passed by reference. The name must differ from `len` and from method names. It may use fieldwise initialization of integer, Boolean and struct fields, or an explicit initializer from the preceding section. An explicit initializer takes the arguments after its receiver. Fieldwise initialization accepts no forwarded borrows. Every original fieldwise construction remains available, and both forms meet the shared rules for construction.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.expr MojoGrimoire.Soundness.StructFunctions.v1.argument MojoGrimoire.Soundness.StructFunctions.v1.arguments MojoGrimoire.Soundness.StructFunctions.v1.argument_of_expr
Integer and Boolean literals, variables other than struct parameters, scalar field reads, ordinary function calls and operators form scalar expressions. Callee names must differ from struct parameter names. Every scalar expression can serve as an argument. An argument can also construct a struct. An ordinary call or an explicit initializer may receive a forwarded borrow at a read-only struct parameter. In `Box(p.seed, x, p.seed)`, for example, the first and last arguments may borrow the same struct field while the middle argument supplies a mutable integer. Validation determines type agreement and exclusive access.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.stmt MojoGrimoire.Soundness.StructFunctions.v1.block MojoGrimoire.Soundness.StructFunctions.v1.function MojoGrimoire.Soundness.StructFunctions.v1
Functions take scalar and read-only struct parameters and return `None`, `Int` or `Bool` by value. They can call functions, return, declare and assign scalars, print scalar expressions, branch and loop. List locals have names distinct from all parameters. Their literal elements keep the original scalar restrictions. A list local may be read only through the standard library's `len`. Declarations and assignments cannot target a struct parameter. Struct declarations must have no destructor and remain unchanged when destruction is made explicit.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.expr_of_field MojoGrimoire.Soundness.StructFunctions.v1.argument_of_field MojoGrimoire.Soundness.StructFunctions.v1.arguments_of_field MojoGrimoire.Soundness.StructFunctions.v1.stmt_of_struct MojoGrimoire.Soundness.StructFunctions.v1.block_of_struct MojoGrimoire.Soundness.StructFunctions.fieldwise.included
Every scalar expression, argument, statement and block of the original fragment remains in the wider grammar. In particular, argument lists that forward no borrows need no extra condition on the parameter positions. Thus every program of the original fieldwise fragment remains in `StructFunctions`.
:::

:::readable MojoGrimoire.Soundness.StructFunctions MojoGrimoire.Soundness.StructFunctions.v1.contains
`StructFunctions` denotes `StructFunctions.v1`. Its programs may forward read-only struct borrows and construct arguments with explicit initializers.
:::

```pins
MojoGrimoire.Soundness.StructFunctions.v1.constructorCall 4980368437825842130

MojoGrimoire.Soundness.StructFunctions.v1.parameters 10403666865013028511

MojoGrimoire.Soundness.StructFunctions.v1.constructorCall_of_fieldwise 16600955263604725783

MojoGrimoire.Soundness.StructFunctions.v1.constructorCall_ops 5599955384287046742

MojoGrimoire.Soundness.StructFunctions.v1.expr 8636697923256962689

MojoGrimoire.Soundness.StructFunctions.v1.argument 10147312618656772586

MojoGrimoire.Soundness.StructFunctions.v1.arguments 17830507706855704132

MojoGrimoire.Soundness.StructFunctions.v1.argument_of_expr 7415854057607606438

MojoGrimoire.Soundness.StructFunctions.v1.stmt 11401160206856269550

MojoGrimoire.Soundness.StructFunctions.v1.block 15434985221050189532

MojoGrimoire.Soundness.StructFunctions.v1.function 455116061542006457

MojoGrimoire.Soundness.StructFunctions.v1 4565340407519680634

MojoGrimoire.Soundness.StructFunctions.v1.expr_of_field 17192431872204567045

MojoGrimoire.Soundness.StructFunctions.v1.argument_of_field 12100658349436444346

MojoGrimoire.Soundness.StructFunctions.v1.arguments_of_field 10989875127529477923

MojoGrimoire.Soundness.StructFunctions.v1.stmt_of_struct 9621563920109652225

MojoGrimoire.Soundness.StructFunctions.v1.block_of_struct 12044456235980898651

MojoGrimoire.Soundness.StructFunctions.fieldwise.included 12135872481275206344

MojoGrimoire.Soundness.StructFunctions 14620526451221168819

MojoGrimoire.Soundness.StructFunctions.v1.contains 10251566551934074310
```
