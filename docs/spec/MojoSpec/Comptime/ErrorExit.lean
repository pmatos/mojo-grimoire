import VersoManual
import MojoGrimoire.Comptime.ErrorExit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The generic exit of a with statement" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ErrorExit MojoGrimoire.Comptime.errorExitOf MojoGrimoire.Comptime.toldExit MojoGrimoire.Comptime.withErrorExit
*Rule: an `__exit__` with parameters in brackets.* The name of a type is no manager, and is
rejected as one later. When the `__exit__` for errors of
the manager has parameters in brackets, they get their values from a call with the
error of a handler for all errors of the body, after the body. That error is
an `Error` when nothing in the body raises. So in

```
def __exit__[Q: Copyable](self, e: Q) -> Bool: ...

with M():
    raise Oops(1)
```

`Q` is `Oops`. When this type does not have what the bound of `Q` asks for, the
`with` is `noMatchingMethod`, after the errors of its body. An `__exit__` that only an extension declares
is none of the manager's.
:::

:::readable MojoGrimoire.Comptime.withHeld
*Rule: a manager that holds a function.* When a function in the manager refers to
variables of the block, `__enter__` and `__exit__` take these variables as any method
does (`valueArgs`). So

```
def main():
    var least = 3
    with Check(lambda (n: Int) {imm} -> Bool: n > least):
        print("body")
```

uses `least` at the end of the `with`, where `__exit__` runs.
:::

:::readable MojoGrimoire.Comptime.boundTakesError
*Rule: a manager of a type parameter.* In a function that takes the manager as a value of
a type parameter, only the `__exit__` methods that the bounds of the parameter
promise count. If none of them takes an error, the plain one runs on an error too,
whatever else the type of the manager has.
:::

:::readable MojoGrimoire.Comptime.isBareHandler
*Definition: a handler for a generic struct.* A handler `except X:` may name a generic
struct without its parameters, a type that no error has.
:::

:::readable MojoGrimoire.Comptime.Scope.inside
*Definition: the scope inside a statement.* The names of a block that stands in a
statement, such as a handler, are looked up inside of that statement.
:::

```pins
MojoGrimoire.Comptime.withHeld 10172708006806413079

MojoGrimoire.Comptime.ErrorExit 11747522450862004040

MojoGrimoire.Comptime.errorExitOf 5124694093226586710

MojoGrimoire.Comptime.toldExit 1943343700782449062

MojoGrimoire.Comptime.withErrorExit 4390445965565330492

MojoGrimoire.Comptime.boundTakesError 3224805747861915424

MojoGrimoire.Comptime.Scope.inside 17518682725612139689

MojoGrimoire.Comptime.isBareHandler 10102202291870159076
```
