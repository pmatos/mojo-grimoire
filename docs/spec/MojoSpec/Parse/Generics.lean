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

:::readable MojoGrimoire.Parse.explicitCall MojoGrimoire.Parse.renameCall
*Definition: the calls that name types.* A call `g[S](x)` of a generic
function, which reads as the call of a value at an index, calls the
instance `g[S]`. A type's name in a call, a construction, a type
argument of an instance, the type of an element of a tuple or the type of
a static call `T.m(…)`, is
renamed with the type.
:::

:::readable MojoGrimoire.Parse.boundMethods MojoGrimoire.Parse.archetype MojoGrimoire.Parse.boundMarkers
*Rule: what an archetype has.* The archetype of a type parameter has no
fields and no initializer. It has every method that its bounds require,
inherit or default, each a requirement, with the trait standing for the
archetype, and the comparisons that `Equatable` and `Comparable` promise.
Its static methods are its bounds' static methods.
Its values are copied implicitly under `ImplicitlyCopyable`, by `.copy()`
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

:::readable MojoGrimoire.Parse.Place.callNames MojoGrimoire.Parse.Expr.callNames MojoGrimoire.Parse.Expr.listCallNames MojoGrimoire.Parse.Stmt.callNames MojoGrimoire.Parse.Stmt.blockCallNames MojoGrimoire.Parse.programCallNames MojoGrimoire.Parse.withInstances MojoGrimoire.Parse.inferInstances MojoGrimoire.Parse.instanceRounds MojoGrimoire.Parse.Ty.structNames MojoGrimoire.Parse.FnParams.structNames
*Rule: the instances a program has.* A program has each instance that one
of its bodies or one of its instances' bodies calls, found round by
round, after its other declarations; an instance of a generic method is
one more method of its struct. An instance that calls its function
at a deeper type makes another each round; the rounds are bounded.
:::

```pins
MojoGrimoire.Parse.instanceOf 9950552048743728914

MojoGrimoire.Parse.Place.mapIn 7105792341202715652

MojoGrimoire.Parse.Expr.mapIn 10923075670215793462

MojoGrimoire.Parse.Expr.listMapIn 7342565312230480599

MojoGrimoire.Parse.Stmt.mapIn 10471663708427250983

MojoGrimoire.Parse.Stmt.blockMapIn 9773010686317685097

MojoGrimoire.Parse.FunDecl.mapIn 10489750288332999797

MojoGrimoire.Parse.mapFuns 10432834559180505648

MojoGrimoire.Parse.explicitCall 5665177731589489722

MojoGrimoire.Parse.renameCall 1202771124076482581

MojoGrimoire.Parse.boundMethods 7228173014138586784

MojoGrimoire.Parse.archetype 10521302252016978631

MojoGrimoire.Parse.withArchetypesOf 13464554288391972533

MojoGrimoire.Parse.withArchetypes 5752448352754833453

MojoGrimoire.Parse.Place.callNames 16024509301732454107

MojoGrimoire.Parse.Expr.callNames 1377247026674712256

MojoGrimoire.Parse.Expr.listCallNames 16478603380546500631

MojoGrimoire.Parse.Stmt.callNames 12367802163332785639

MojoGrimoire.Parse.Stmt.blockCallNames 14419460946523893743

MojoGrimoire.Parse.programCallNames 15874276492744457810

MojoGrimoire.Parse.withInstances 11060044455960399547

MojoGrimoire.Parse.inferInstances 12605723307374730770

MojoGrimoire.Parse.instanceRounds 13018609152452998201

MojoGrimoire.Parse.Ty.structNames 12510233686119910091

MojoGrimoire.Parse.FnParams.structNames 13919014169902147488

MojoGrimoire.Parse.boundMarkers 6367148917348916238

MojoGrimoire.Parse.markVia 7459767573161216108
```
