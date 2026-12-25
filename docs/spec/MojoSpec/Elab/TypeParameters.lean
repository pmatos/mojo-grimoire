import VersoManual
import MojoGrimoire.Elab.TypeParameters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Elab.TypeParameters` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Values of a type parameter: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.typesGiven MojoGrimoire.Elab.typeParameter MojoGrimoire.Elab.bodyEnv
*Definition: the types that type parameters stand for.* In the body of a function,
they are those given to its own type parameters and to those of the struct that declares it,
for a method with `self` and for a static one.
:::

:::readable MojoGrimoire.Elab.ofTypeParameter
*Rule: a value of a type parameter is copied at its last use.* In

```
def keep[X: ImplicitlyCopyable & Deinitable](var a: X) -> X:
    var b = a
    return b
```

both `a` and `b` are copied, and die right after, where a function that takes a struct
`T` moves them. A copy that nothing reads is made too. `a^` moves `a`, and a value
of the type `List[X]` moves at its last use as any other.
:::

```pins
MojoGrimoire.Elab.typesGiven 14301740963750850269

MojoGrimoire.Elab.typeParameter 2343228164826392381

MojoGrimoire.Elab.bodyEnv 13934449182410750094

MojoGrimoire.Elab.ofTypeParameter 2707333270217874257
```
