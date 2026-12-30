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

:::readable MojoGrimoire.Parse.inferBlock MojoGrimoire.Parse.inferHandlers MojoGrimoire.Parse.inferCases MojoGrimoire.Parse.testedLoop MojoGrimoire.Parse.BodyScope.inferStmt
*Definition: statements and blocks.*
The header of `for x in r:` takes a range value in the enclosing
scope. It declares a private cursor initialized with a copy of that
value, then a loop that tests the cursor for another element. Each
iteration first takes that element into a fresh binding of `x`, or
discards it for `_`. The element type determines the counter's type, which in a loop that runs
is an integer or a floating-point type.
A Boolean bound gives `Bool` while the body is typed, before the
numeric constraint applies. A direct reference to the binding may change its
value without affecting the cursor. The cursor name includes the number
of names in scope, which increases with each new cursor, so that the
loops in scope have distinct cursors.
A loop over a list or an array instead binds the source once and uses its
element type. Forward iteration takes ownership when given a new list or
a transfer. Iteration over a place or a reversed view borrows it. A loop over
a dictionary is the one of `dictLoop?`, and gives one name a value, and one over a struct of the program is
the one of its own iterator. The
statements that take a tuple apart are inferred as the section on the types
of unpacking says, each in the scope of the ones before it. Those that take a
pattern become the statements that the chapter on pattern matching gives, and
the block of a case is inferred where its names stand for known parts.
A block is inferred in order, each statement seeing the variables declared before it;
the variables of an inner block do not leave it. A statement that holds a
conditional expression comes after the statements that make its value. Those
of a loop's condition run before each round: the loop is then one without
end, whose body starts with them and leaves the loop when the condition does
not hold. The body of a `try` is inferred before its handlers, since the types of
errors that it raises give each handler's variable its type (`handledTry`). A
`with` is replaced by what it stands for once its manager is inferred, and its
body once the target has its type.
:::

:::readable MojoGrimoire.Parse.loopKept
*Rule: places in the pattern of a loop.* In `for xs[f()], b in ps`, each round finds the
places before any part of the element is assigned, as `xs[f()], b = e` does before
`e`.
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

:::readable MojoGrimoire.Parse.FunDecl.inferStart MojoGrimoire.Parse.inferFun MojoGrimoire.Parse.inferStruct MojoGrimoire.Parse.inferProgram MojoGrimoire.Parse.unlocated MojoGrimoire.Parse.withOwners MojoGrimoire.Parse.lowered MojoGrimoire.Parse.loweredFun MojoGrimoire.Parse.startingProgram MojoGrimoire.Parse.inferRaw MojoGrimoire.Parse.parse MojoGrimoire.Parse.supplied MojoGrimoire.Parse.inferDeclared MojoGrimoire.Parse.inferWithTuples
*Definition: parsing a program.* Inference resolves the collection
names in a signature (`collectionTypes`) and starts each function from its
parameters, and each destructor from `self`, with what the
callees of the program resolve to (`resolvedInOrder`). The values a function returns
are expected to have its result type, a reference's included: a literal
returned there is checked against it before it is found to be no
location. The hidden variables of a function that hold what its views show
are numbered once it is inferred (`numberedViews`). The library's
declarations for the surroundings are added first (`withInput`). Reading a program splits
its text into tokens and reads its syntax and binds the builtin type names
that a struct of the program takes (`bindBuiltinNames`). It then (`unlocated`) makes each type
parameter of a generic function stand for its archetype
(`withArchetypes`), marks the types
whose name a variable hides (`markHidden`), replaces `Self` in each
struct's fields and methods (`resolveSelf`), gives each loop counter and
declaration that shadows a variable of an enclosing block a name of its
own (`unshadow`). In that program it finds the origins in the types of each
signature (`lowered`, `withOwners`, `declaredOrigins`). It then (`supplied`) gives each
declaration of a set of
overloads a name of its own (`renameOverloads`), gives each struct the
initializer that `Defaultable` derives (`supplyDefaultInits`) and the
default bodies of the traits it declares, and each trait its parents'
methods (`supplyTraitMethods`), supplies comparison
methods from the declared traits (`supplyComparisons`), replaces each function
that takes any number of arguments by its copies (`withPacks`, `withKeywords`) and infers inside
every declaration
(`inferRaw`), with each instance of a generic function that a body calls
declared after the others (`inferInstances`) and each type of tuples that
the program uses declared after those (`inferWithTuples`), with a method for
each destructor when some body names one (`withDestructors`), and each transfer that a
call borrows written as a borrowed place (`borrowProgram`). What a call that
never returns uses is written out after that (`withNever`). Last come the copies that a
generic function makes (`withGenericCopies`) and the values that a `ref` is given,
each in a variable (`withHeldCopies`), then what an optional value made of the number of a file holds (`withNiches`),
and the calls that leave out an origin which no argument gives (`withUngivenOrigins`).
Each initializer that a struct declares before its last gets a name of its
own (`renameInits`), and is read as a method is. The constructs outside the subset
are found apart, by `parseSubset`.
:::

:::readable MojoGrimoire.Parse.FunDecl.isInstance
*Definition: an instance.* A function is an instance when it was made from a declaration with
parameters, for one choice of them, or is a method of a struct made so.
:::

```pins
MojoGrimoire.Parse.FunDecl.inferStart 5974438327503813745

MojoGrimoire.Parse.inferBlock 1607027600399291429

MojoGrimoire.Parse.borrowReturned 12332865618774445651

MojoGrimoire.Parse.borrowReturnedIn 12841862630703243879

MojoGrimoire.Parse.inferFun 17036444785794339049

MojoGrimoire.Parse.inferStruct 17090062889218876520

MojoGrimoire.Parse.inferProgram 1075477745676165813

MojoGrimoire.Parse.inferRaw 11563508204372126902

MojoGrimoire.Parse.lowered 503761073909233859

MojoGrimoire.Parse.loweredFun 7256240570799998266

MojoGrimoire.Parse.unlocated 540926946809526528

MojoGrimoire.Parse.parse 12017452527819454013

MojoGrimoire.Parse.supplied 14225153016888988271

MojoGrimoire.Parse.inferDeclared 8777576270754594278

MojoGrimoire.Parse.inferWithTuples 2421543642703986318

MojoGrimoire.Parse.testedLoop 6407391156893366924

MojoGrimoire.Parse.inferHandlers 3847062977018956429

MojoGrimoire.Parse.inferCases 9207745486848029040

MojoGrimoire.Parse.BodyScope.inferStmt 14481536187947328967

MojoGrimoire.Parse.loopKept 6584674414241674276

MojoGrimoire.Parse.FunDecl.isInstance 10834814493717511927

MojoGrimoire.Parse.withOwners 14514427951969561772

MojoGrimoire.Parse.startingProgram 13478706861888689272
```
