import VersoManual
import MojoGrimoire.Comptime.NamedMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods of a struct with parameters named without a call: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.withNamedMethods
*Rule: a method named without a call.* The name of a method means the same on a value of a
struct with parameters as on one of any other struct: it is no value, and naming it is
`unsupportedBoundMethod`, or `ambiguousCall` where the struct has several methods of that name.
As an argument it fits nothing, and nothing can be assigned to it:

```
struct S[n: Int]:
    def __init__(out self): pass
    def m(self) -> Int: return Self.n

def main():
    var s = S[3]()
    var f = s.m  # unsupportedBoundMethod
```

Only a program that has an error already is read with these methods, since a name that the struct
does not have is one.
:::

```pins
MojoGrimoire.Comptime.withNamedMethods 8290314575386052794
```
