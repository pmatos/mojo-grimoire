import VersoManual
import MojoGrimoire.Parse.HasherSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The trait Hasher and hash with a hasher" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.hasherTraitSource MojoGrimoire.Parse.declaresHasher MojoGrimoire.Parse.namesHasher
*Rule: `Hasher`.* A type is a `Hasher` if it has three methods: `_update_with_simd`,
which takes a number of any type and any length, `update`, which takes a view of bytes,
and `finish`, which reads the hasher and gives a `UInt64`. A struct that names `Hasher`
and lacks one of them, or has one that does not fit, is a `traitConformance` error. A file that
imports `Hasher` can use it as any trait of the prelude, for example in `conforms_to(T, Hasher)`.
:::

:::readable MojoGrimoire.Parse.hashWithSource MojoGrimoire.Parse.hashWithName MojoGrimoire.Parse.hashWithCall MojoGrimoire.Parse.withHasher
*Rule: `hash[HasherType=H](x)`.* The call makes a hasher of the type $`H` with no
arguments, takes $`x` into it and gives what its `finish` gives. So $`H` must be
`Defaultable`, `Hasher` and `Deinitable`, and the hasher is destroyed at the end of the
call. `hash[H](x)` is the same call. A type without one of the traits is a `typeMismatch`.
:::

```pins
MojoGrimoire.Parse.hasherTraitSource 206497700942982758

MojoGrimoire.Parse.declaresHasher 16524490482930286395

MojoGrimoire.Parse.hashWithSource 17255377778405106365

MojoGrimoire.Parse.hashWithName 16589920482241968908

MojoGrimoire.Parse.hashWithCall 6999581408324832015

MojoGrimoire.Parse.withHasher 4167133502094682968

MojoGrimoire.Parse.namesHasher 17317622696295023821
```
