import VersoManual
import MojoGrimoire.Parse.Infer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Infer`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Type inference: readable blocks" =>

:::moduleDocs
:::

Type inference for what a program leaves open: the type of a variable
declared as `var x = e`, and the type of a literal `[e₁, …, eₙ]`. This
section infers blocks, functions and the program; the statements that hold
no block are the section before.

A function that returns a reference borrows a returned
$`p\,\hat{}`: it is the place $`p\,\hat{}` (`borrowReturned`).

:::readable MojoGrimoire.Parse.inferStmt MojoGrimoire.Parse.inferBlock
*Definition: statements and blocks.*
The header of `for x in r:` takes a range value in the enclosing
scope. It declares a private cursor initialized with a copy of that
value, then a loop that tests the cursor for another element. Each
iteration first takes that element into a fresh binding of `x`, or
discards it for `_`. The element type determines the counter's type. It is `Int` for every loop that runs.
A Boolean bound gives `Bool` while the body is typed, before the
numeric constraint applies. A direct reference to the binding may change its
value without affecting the cursor. The cursor name includes the number
of names in scope, which increases with each new cursor, so that the
loops in scope have distinct cursors.
A loop over a list or an array instead binds the source once and uses its
element type. Forward iteration takes ownership when given a new list or
a transfer. Iteration over a place or a reversed view borrows it. The
statements that take a tuple apart are inferred as the section on the types
of unpacking says, each in the scope of the ones before it.
A block is inferred in order, each statement seeing the variables declared before it;
the variables of an inner block do not leave it. A bare name in a
`return` that spells the result's `out` parameter is rejected even when
an inner variable shadows it. Other returned expressions initialize the
`out` parameter before the function exits.
:::

:::readable MojoGrimoire.Parse.borrowReturned MojoGrimoire.Parse.borrowReturnedIn
*Definition: a returned transfer.* In a function that returns a reference,
each returned $`p\,\hat{}`, also inside an `if` or a loop, is the place
$`p\,\hat{}`: Mojo borrows $`p` there and does not move it. The reference
names $`p`, and its origin is checked as for `return p`. Unlike `return p`,
the value $`p` must be whole, and $`p` may be neither a borrowed parameter
nor an element or a place reached through a `ref` binding. A `var`
parameter returned this way lives until the `return`.
:::

:::readable MojoGrimoire.Parse.FunDecl.inferStart MojoGrimoire.Parse.inferFun MojoGrimoire.Parse.inferStruct MojoGrimoire.Parse.inferProgram MojoGrimoire.Parse.inferRaw MojoGrimoire.Parse.parse MojoGrimoire.Parse.inferDeclared MojoGrimoire.Parse.inferWithTuples
*Definition: parsing a program.* Inference resolves the collection
names in a signature (`collectionTypes`) and starts each function from its
parameters, and each destructor from `self`, with the structs that the
program's declarations resolve in their order (`resolvedInOrder`). The values a function returns
are expected to have its result type, a reference's included: a literal
returned there is checked against it before it is found to be no
location. Reading a program splits
its text into tokens and reads its syntax, binds the builtin type names
that a struct of the program takes (`bindBuiltinNames`), makes each type
parameter of a generic function stand for its archetype
(`withArchetypes`), marks the types
whose name a variable hides (`markHidden`) and the fields of the type `List`
(`markPreludeFields`), replaces `Self` in each
struct's fields and methods (`resolveSelf`), gives each loop counter and
declaration that shadows a variable of an enclosing block a name of its
own (`unshadow`), gives each
declaration of a set of
overloads a name of its own (`renameOverloads`), gives each struct the
default bodies of the traits it declares, and each trait its parents'
methods (`supplyTraitMethods`), supplies comparison
methods from the declared traits (`supplyComparisons`) and infers inside
every declaration
(`inferRaw`), with each instance of a generic function that a body calls
declared after the others (`inferInstances`) and each type of tuples that
the program uses declared after those (`inferWithTuples`), and each transfer that a
call borrows written as a borrowed place (`borrowProgram`).
The initializers a struct declares before its last (`replacedInits`) are
left as written: nothing runs them. The constructs outside the subset
are found apart, by `parseSubset`.
:::

:::readable MojoGrimoire.Parse.bindTargets
*Rule: a destination in its block.* The values that a write saves before
it runs, as *Destinations of writes* says, are declared in order in the
block of the write, each in scope for the next and for the write. The
element that `p op= e` reads through a getter, to write it through a
setter, is read after the value (`lateStore`).
:::

```pins
MojoGrimoire.Parse.FunDecl.inferStart 3901027189710351373

MojoGrimoire.Parse.inferStmt 14011551156720261602

MojoGrimoire.Parse.inferBlock 244740846581827840

MojoGrimoire.Parse.borrowReturned 12098330295528288373

MojoGrimoire.Parse.borrowReturnedIn 5092643093023748585

MojoGrimoire.Parse.inferFun 10865010196229957111

MojoGrimoire.Parse.inferStruct 16699222060541322111

MojoGrimoire.Parse.inferProgram 8097177025292747373

MojoGrimoire.Parse.inferRaw 8168286753656263273

MojoGrimoire.Parse.parse 11898110500683748399

MojoGrimoire.Parse.bindTargets 18240479074410525454

MojoGrimoire.Parse.inferDeclared 8440095016835423188

MojoGrimoire.Parse.inferWithTuples 4591663262192916132
```
