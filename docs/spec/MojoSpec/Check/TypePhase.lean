import VersoManual
import MojoGrimoire.Check.TypePhase
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.TypePhase`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The type phase: readable blocks" =>

:::moduleDocs
:::

The type phase resolves each free function's signature and each struct's
own declaration in the order of the source, and then checks each struct's
members.

:::readable MojoGrimoire.Check.paramStruct MojoGrimoire.Check.resolveReached MojoGrimoire.Check.resolveConformances MojoGrimoire.Check.resolveParams MojoGrimoire.Check.resolveSignature
*Rule: a signature resolves the structs it names.* The parameters resolve
in their order, and then the result. A list or an array of a struct, under
any number of lists and arrays, resolves that struct's declaration at the
function's place, as a field does (`resolveStruct`). A `mut`, `var` or
`ref` parameter resolves it only through a list or an array of lists or
arrays: `mut x: List[Pair]` resolves nothing, and `mut x:
List[List[Pair]]` resolves `Pair`. A parameter of the struct's own type
resolves nothing of its declaration, and neither does a type in the body.
But every struct that a parameter's type or the result names, itself or
as its elements and under any convention, has its conformances checked
there (`checkConformances`). Each parameter is checked whole before the
next: its type, a type that no declaration names being the error at the
function, then the conformances of the structs it names, an unknown trait
being the error at the struct, then a `deinit` convention, which only a
method's `self` may have, then its struct, then a name repeated from an
earlier parameter, `duplicate`. So `def g(deinit x: Nope)` is the unknown
type, `def g(deinit x: S)` is `S`'s unknown trait, if it has one, and
`def g(x: Int, x: List[Pair])` is `Pair`'s cycle.
:::

:::readable MojoGrimoire.Check.checkTypes
*Rule: the type phase.* The type phase follows Mojo's first pass. First, no
struct has the name of another struct or of a function. Then, in the
order of the declarations in the source, each free function, its name
checked, then that it has at most one `out` parameter, and then its
signature resolved at the function's place, with `main`'s parameters and
result resolved before it must take nothing and return nothing, before its
body, and
a function of the name of an earlier one at its place; and each struct's
own declaration, resolved unless a struct before it resolved it
(`resolveStruct`). Last,
each struct's members, in the order of the declarations, and a method
that redefines an earlier one of its name rejected with them, by name. A body that can reach its end without returning the result
it declares is not rejected there: the type phase gives it to the flow
phase.
:::

```pins
MojoGrimoire.Check.paramStruct 5360124173207051785

MojoGrimoire.Check.resolveReached 2358794086127570018

MojoGrimoire.Check.resolveConformances 10174723016195301679

MojoGrimoire.Check.resolveParams 2087275070777312758

MojoGrimoire.Check.resolveSignature 8859326389082911009

MojoGrimoire.Check.checkTypes 6164581579148170896
```
