import VersoManual
import MojoGrimoire.Check.HeldCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Static methods and origins" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.namedCallee MojoGrimoire.Check.namedOrigins MojoGrimoire.Check.inNamed MojoGrimoire.Check.namedSignature
*Rule: the origins of a struct that a call names.* Let `V` be a struct with the origin parameter `o`, and `make` a
method without `self`.

- `V[origin_of(a)].make(p)` gives `Self.o` the place `a` in every type of the signature of `make`. The place is one
  of the caller, also when `make` has a parameter that is called `a`.
- `V.make(p)` and `V[_].make(p)` leave `Self.o` to the arguments. A parameter `ref [Self.o] x` or one whose type names
  `Self.o` then says what it is.
- When no parameter of `make` names `Self.o`, such a call has an argument too few and is `arityMismatch`.
:::

```pins

MojoGrimoire.Check.namedCallee 11293083115119485236

MojoGrimoire.Check.namedOrigins 11891089929826029537

MojoGrimoire.Check.inNamed 7735685505838818577

MojoGrimoire.Check.namedSignature 8978862797549574791
```
