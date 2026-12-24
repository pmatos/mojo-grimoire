import VersoManual
import MojoGrimoire.Parse.Generics
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Generics` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Archetypes and instances: readable blocks" =>

:::moduleDocs
:::

A generic function is checked once, with each type parameter standing
for its archetype, and runs as the instances its calls name.

:::readable MojoGrimoire.Parse.Place.mapIn MojoGrimoire.Parse.Expr.mapIn MojoGrimoire.Parse.Expr.listMapIn MojoGrimoire.Parse.Stmt.mapIn MojoGrimoire.Parse.Stmt.blockMapIn MojoGrimoire.Parse.FunDecl.mapIn MojoGrimoire.Parse.mapFuns
*Definition: types and expressions mapped through a declaration.* A
change of the types and of the expressions of a declaration reaches every
type and expression its body holds, inner ones first.
:::

:::readable MojoGrimoire.Parse.explicitCall MojoGrimoire.Parse.construct MojoGrimoire.Parse.renameCall
*Definition: the calls that name types.* A call `g[S](x)` of a generic
function, which reads as the call of a value at an index, calls the
instance `g[S]`, and `g[](x)` is `g(x)`. A type's name in a call, a construction, a type
argument of an instance, the type of an element of a tuple, a type that a
variant is asked for or the type of a static call `T.m(…)`, is
renamed with the type. The construction `T(…)` of a type parameter means what the
construction of its type argument written in its place does: `T()` is `0` for
`Int` and an empty list for a type of lists. An array's type is constructed
by its own constructors, which take no elements by position.
:::

:::readable MojoGrimoire.Parse.boundMethods MojoGrimoire.Parse.archetype MojoGrimoire.Parse.boundMarkers
*Rule: what an archetype has.* The archetype of a type parameter has no
fields, and an initializer only under `Defaultable`, one that takes nothing. It has every method that its bounds require,
inherit or default, each a requirement, with the trait standing for the
archetype, the comparisons that `Equatable` and `Comparable` promise, the
method that a trait of the prelude such as `Sized` or `Boolable` requires, and the `__isnot__` of
`Identifiable`.
Its static methods are its bounds' static methods.
Its values are copied implicitly under `ImplicitlyCopyable` or `TrivialRegisterPassable`, by `.copy()`
under `Copyable`, and not at all otherwise.
:::

:::readable MojoGrimoire.Parse.withArchetypesOf MojoGrimoire.Parse.withArchetypes
*Definition: a generic function with its archetypes.* Each type parameter
stands for its archetype in the function's parameters, result and body,
and the archetypes stand just before the function, where their bounds
are checked. A generic method's archetypes stand just before its struct.
:::

:::readable MojoGrimoire.Parse.instanceOf MojoGrimoire.Parse.markVia
*Definition: an instance.* The instance of a generic function at type
arguments that meet its bounds is the function with each archetype
replaced by its type argument, in its types and in the calls it holds.
A keyword in a call through the type parameter still names a parameter of
the bound's method.
:::

:::readable MojoGrimoire.Parse.namedValue MojoGrimoire.Parse.Place.callNames MojoGrimoire.Parse.Expr.callNames MojoGrimoire.Parse.Expr.listCallNames MojoGrimoire.Parse.Stmt.callNames MojoGrimoire.Parse.Stmt.blockCallNames MojoGrimoire.Parse.programCallNames MojoGrimoire.Parse.Program.adding MojoGrimoire.Parse.withInstances MojoGrimoire.Parse.inferInstances MojoGrimoire.Parse.instanceRounds MojoGrimoire.Parse.Ty.structNames MojoGrimoire.Parse.FnParams.structNames
*Rule: the instances a program has.* A program has each instance that one
of its bodies or one of its instances' bodies calls, found round by
round, after its other declarations; an instance of a generic method is
one more method of its struct, also when an operator calls it. An instance that calls its function
at a deeper type makes another each round; the rounds are bounded.
The types of vectors that a call takes or gives count as names it calls, and so
does a type of the library before a member that the program names, as in
`Atomic[Int].load(p)`. A statement that prints calls `print`. A name that stands
for a value is told apart from one that is called. The type that a call of a C function
gives counts too.
:::

```pins
MojoGrimoire.Parse.construct 18361201536860781275

MojoGrimoire.Parse.instanceOf 3533211490298559241

MojoGrimoire.Parse.Place.mapIn 12986724277117548330

MojoGrimoire.Parse.Expr.mapIn 16405464746903944327

MojoGrimoire.Parse.Expr.listMapIn 10189420022278868029

MojoGrimoire.Parse.Stmt.mapIn 12535791301773591899

MojoGrimoire.Parse.Stmt.blockMapIn 16177886872692370435

MojoGrimoire.Parse.FunDecl.mapIn 2443045533299949456

MojoGrimoire.Parse.mapFuns 12855530497966901021

MojoGrimoire.Parse.explicitCall 4990404834385370014

MojoGrimoire.Parse.renameCall 3367039457025626862

MojoGrimoire.Parse.boundMethods 2109914333914403581

MojoGrimoire.Parse.archetype 6882479537361405624

MojoGrimoire.Parse.withArchetypesOf 16981853498928852054

MojoGrimoire.Parse.withArchetypes 12614466434667009243

MojoGrimoire.Parse.Place.callNames 11487682155317027959

MojoGrimoire.Parse.Expr.callNames 12844384159391593110

MojoGrimoire.Parse.Expr.listCallNames 3638063698436451606

MojoGrimoire.Parse.Stmt.callNames 16601492735603956182

MojoGrimoire.Parse.Stmt.blockCallNames 16307860791541051502

MojoGrimoire.Parse.programCallNames 15528716086981656428

MojoGrimoire.Parse.withInstances 13663986111087547292

MojoGrimoire.Parse.inferInstances 10767254307397814825

MojoGrimoire.Parse.instanceRounds 590891863419091774

MojoGrimoire.Parse.Ty.structNames 3902472229289980742

MojoGrimoire.Parse.FnParams.structNames 17090262890851030719

MojoGrimoire.Parse.boundMarkers 9547228752930563086

MojoGrimoire.Parse.markVia 15176819777345817630

MojoGrimoire.Parse.Program.adding 11717016425435840309

MojoGrimoire.Parse.namedValue 6364224630858686277
```
