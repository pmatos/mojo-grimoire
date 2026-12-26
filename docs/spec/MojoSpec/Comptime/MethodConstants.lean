import VersoManual
import MojoGrimoire.Comptime.MethodConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods as constants: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.methodConstant?
*Rule: a method as a constant.* In `comptime h = S.me`, in `apply[S.me]()` and in a call `apply(S.me)`
where a function type bounds the type parameter, `S.me` is the function that calls the method `me` with
its arguments, the first the receiver. It has the parameters of the method, `self` with its convention, so a method with
`mut self` fits `def(mut s: S) thin -> Int`. It must be the only method of its name and
have no parameters in brackets. A method that returns a reference is not covered, nor one whose
`abi(…)` names a value that is computed.
:::

```pins
MojoGrimoire.Comptime.methodConstant? 13497550409832670900
```
