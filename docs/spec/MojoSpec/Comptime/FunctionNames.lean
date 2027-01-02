import VersoManual
import MojoGrimoire.Comptime.FunctionNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.askFunction MojoGrimoire.Comptime.reflectedFunction MojoGrimoire.Comptime.reflectFunctionWord MojoGrimoire.Comptime.functionHandlePrefix MojoGrimoire.Comptime.handledFunction? MojoGrimoire.Comptime.methodNamed
*Rule: the name of a function.* `reflect_fn[f].display_name()` of
`std.reflection` is the name of the function $`f` as it is declared, without its
struct, its parameters in brackets and any backticks. $`f` may be a method, `S.m`, a generic function with its
values, `g[Int]`, or a parameter or a constant that holds a function. The type of that parameter may be another
one, `f: T`, and then an instance whose $`f` is no function fails. The name must
stand for one function: that of several is an `ambiguousCall`, and so is `S.__init__` for a
struct that can be moved or copied, which has more than one initializer.
`get_function_name[f]()` is the same question. More values in brackets than $`f` has
parameters are `arityMismatch`, and a type in the place of $`f` is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.libraryHandle? MojoGrimoire.Comptime.singleFunctions MojoGrimoire.Comptime.severalFunctions MojoGrimoire.Comptime.libraryMethod?
*Rule: the name of a function of the library.* It is told as that of the program's
own functions is, for `print` or `sqrt`. A function that the library declares
several times, such as `range`, is an `ambiguousCall`.

A method of a type of the library is told alike, after the type or after a generic type
without its parameters: `Int.__add__`, `List.append`. An initializer is one of several, and a name that the
type lacks is `unknownAttribute`.
:::

:::readable MojoGrimoire.Comptime.linkageName MojoGrimoire.Comptime.linkageType
*Rule: the full name of a function.* `reflect_fn[f].linkage_name()`, or
`get_linkage_name[f]()`, also says the file, the struct and the types of the
arguments:

```
from std.reflection import get_linkage_name

struct S:
    @staticmethod
    def f(var a: String, *, b: Bool):
        pass

def main():
    print(get_linkage_name[S.f]())  # main::S::f(::String$,b:::Bool)
```

A type of the prelude follows `::` and a struct of the program the name of its file. No name has backticks here.
A `$` says that the function takes its argument over, and a parameter that only a
keyword gives has its name in front. The result and an `out` parameter are not in it. The
full name of a function with parameters in brackets has no text here.
:::

```pins
MojoGrimoire.Comptime.libraryMethod? 5171604235190823938

MojoGrimoire.Comptime.askFunction 2026858980903192922

MojoGrimoire.Comptime.reflectedFunction 15325742960729568715

MojoGrimoire.Comptime.reflectFunctionWord 2486173530550997289

MojoGrimoire.Comptime.functionHandlePrefix 5080675251256842831

MojoGrimoire.Comptime.handledFunction? 1887461288573779867

MojoGrimoire.Comptime.linkageName 17495075516090043234

MojoGrimoire.Comptime.linkageType 8611281232994760665

MojoGrimoire.Comptime.methodNamed 16213154748959309044

MojoGrimoire.Comptime.libraryHandle? 12771745418081316367

MojoGrimoire.Comptime.singleFunctions 12463555038472231454

MojoGrimoire.Comptime.severalFunctions 13567451567636456304
```
