import VersoManual
import MojoGrimoire.Comptime.HeldFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions given for a function type as a trait: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Comptime.Stmt.declared MojoGrimoire.Comptime.Stmt.blockDeclared MojoGrimoire.Comptime.argumentPlace? MojoGrimoire.Comptime.holdsThin MojoGrimoire.Comptime.holdsThinFunction
*Definition: a function held by the running program.* A variable, a parameter or a field of a type
`def(…) thin -> …` holds one, and so does a variable whose first value is the name of a function or another such
variable. A parameter whose type is a type parameter does not.
:::

:::readable MojoGrimoire.Comptime.boundConversionError?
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
same error here.
:::

```pins
MojoGrimoire.Comptime.Stmt.declared 5827224630567631776

MojoGrimoire.Comptime.Stmt.blockDeclared 17161031593183889707

MojoGrimoire.Comptime.argumentPlace? 1396531792911931235

MojoGrimoire.Comptime.holdsThin 1382249133387542303

MojoGrimoire.Comptime.holdsThinFunction 7289994250531569977

MojoGrimoire.Comptime.boundConversionError? 7305032607676527324
```
