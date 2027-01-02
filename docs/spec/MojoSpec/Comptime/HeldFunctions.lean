import VersoManual
import MojoGrimoire.Comptime.HeldFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions given for a function type as a trait: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Stmt.declared MojoGrimoire.Comptime.Stmt.blockDeclared MojoGrimoire.Comptime.argumentPlace? MojoGrimoire.Comptime.holdsThin MojoGrimoire.Comptime.holdsThinFunction
*Definition: a function held by the running program.* A variable, a parameter, a field or a conditional
expression of a type `def(…) thin -> …` holds one, and so does a variable whose first value is the name of a function or another such
variable. A parameter in brackets of such a type holds one too, in the function that it belongs to, and so does a constant declared with
such a type. A parameter whose type is a type parameter does not.
:::

:::readable MojoGrimoire.Comptime.raisesWithReference MojoGrimoire.Comptime.boundConversionError?
*Rule: what such a trait takes.* `[F: def(Int) -> Int](f: F)` takes a function by its name, a constant and a closure. It never takes a
function that the running program holds, though the type of its calls fits:

```
def apply[F: def(Int) -> Int](f: F): ...
def double(x: Int) -> Int: ...

apply(double)
var g = double
apply(g)  # error
```

A function with `*xs` that converts to the trait's type only in a way that is an error for a value of that type is the
same error here. So is one that is declared `raises` and returns a reference, whatever the trait's own result is:

```
def first(mut s: S) raises -> ref[s.n] Int: ...
def use[G: def(mut s: S) raises -> Int](g: G): ...

use(first)  # error
```
:::

```pins
MojoGrimoire.Comptime.Stmt.declared 5827224630567631776

MojoGrimoire.Comptime.Stmt.blockDeclared 17161031593183889707

MojoGrimoire.Comptime.argumentPlace? 1396531792911931235

MojoGrimoire.Comptime.holdsThin 1382249133387542303

MojoGrimoire.Comptime.holdsThinFunction 12292208095059466903

MojoGrimoire.Comptime.boundConversionError? 797516075702627699

MojoGrimoire.Comptime.raisesWithReference 16256928253299409485
```
