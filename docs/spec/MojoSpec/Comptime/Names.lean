import VersoManual
import MojoGrimoire.Comptime.Names
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Looking a name up: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Reader
*Definition: the parts of expansion.* Reading an expression, a place, a type
and a block gives what stands for each in the program without compile-time
code. Reading an expression at compile time gives what it means.
:::

:::readable MojoGrimoire.Comptime.sourceStruct? MojoGrimoire.Comptime.signature? MojoGrimoire.Comptime.declScope MojoGrimoire.Comptime.constMeanings MojoGrimoire.Comptime.constantOf MojoGrimoire.Comptime.promised
*Definition: constants and their declarations.* A constant belongs to the
file, to a struct or a trait, or to a block. `comptime a, b = e` declares one
for each part of `e`. A constant that a trait declares without a value is known
of a type parameter with that trait only by its type or its bounds.
:::

:::readable MojoGrimoire.Comptime.isPlainType MojoGrimoire.Comptime.isBasic MojoGrimoire.Comptime.compute
*Rule: a constant is computed when it is used.* It is computed at most once
for each set of values of the parameters around it, in the scope of its own
declaration. A constant that nothing uses is checked, but not computed. One
that needs its own value is `recursiveStruct`. A constant with a declared type
holds a value of that type, or a type when that is a trait, so
`comptime C: Int = Int` is `typeMismatch`. A parameter in brackets does not
convert: with `[N: Int]`, `comptime K: Bool = N` is `typeMismatch` too.
:::

:::readable MojoGrimoire.Comptime.checkerOf MojoGrimoire.Comptime.force MojoGrimoire.Comptime.markedUse
*Rule: a constant is checked when it is first used.* Its own errors come
before those of the statement that uses it, at the place of the use among what
that statement needs: in `f(zz, N)` the unknown `zz` comes before an error in
the value of `N`. So `comptime A = B` reports the error of `B` before its own.
A constant that is wrong is an error only once, however often it is used.
:::

:::readable MojoGrimoire.Comptime.memberOf MojoGrimoire.Comptime.isMemberName
*Rule: members of types.* In a struct, `Self.k` is the parameter or the
constant `k` of the struct. `P[3].k` is that of the type `P[3]`, and `p.k` that
of the type of the value `p`. A constant that a trait gives a value belongs to
every struct with the trait that gives none of its own.
:::

:::readable MojoGrimoire.Comptime.unknownIn MojoGrimoire.Comptime.notType
*Rule: no type where a type is expected.* What stands in the place of a type and
is none is `typeMismatch`, but a name that nothing declares is
`unknownVariable`.
:::

:::readable MojoGrimoire.Comptime.typeOf MojoGrimoire.Comptime.preludeType? MojoGrimoire.Comptime.dynamicError
*Definition: variables in compile-time code.* A variable of the running
program has no value at compile time, so using one there is `valueAsType`, or
the error of its type. The name of a type of the prelude, such as `Int` or
`NoneType`, names that type there too.
:::

:::readable MojoGrimoire.Comptime.madeImplicitly MojoGrimoire.Comptime.use
*Rule: using a constant in the running program.* A use of a constant makes a
fresh value of it where it stands. Only a value of a type that is copied
implicitly is made so. For any other type, such as a list, the use is
`notMaterializable`: the program writes `materialize[N]()`, or asks for what it needs at compile
time, `comptime (len(N))`. In compile-time code a constant is used without being
made. A variable of the running program has no value there. A constant that
holds a type gives the running program the value that the name of the type is.
:::

:::readable MojoGrimoire.Comptime.construct MojoGrimoire.Comptime.callOf
*Rule: calling a constant.* A constant that holds a type creates a value where
it is called. The arguments of an array's type are its elements, unless one is
given by name. A constant that holds a function calls it. Any other value is
called as a value of the running program is: a type with no `__call__` is
`missingMethod`, after the errors of the arguments. Such a value is not made for
the call, so a list is no `notMaterializable` here.
:::

```pins
MojoGrimoire.Comptime.isPlainType 9481613131335148780

MojoGrimoire.Comptime.isBasic 6723348988203480327

MojoGrimoire.Comptime.Reader 5288690669486932734

MojoGrimoire.Comptime.sourceStruct? 9385721607632723159

MojoGrimoire.Comptime.signature? 11374485088318994690

MojoGrimoire.Comptime.declScope 9991891437438598929

MojoGrimoire.Comptime.constMeanings 12430836975494899880

MojoGrimoire.Comptime.constantOf 15713614287339604202

MojoGrimoire.Comptime.promised 12231161122837599063

MojoGrimoire.Comptime.force 8457803810505065450

MojoGrimoire.Comptime.memberOf 7209269443240763368

MojoGrimoire.Comptime.isMemberName 3036078977370244805

MojoGrimoire.Comptime.unknownIn 4915507254868261332

MojoGrimoire.Comptime.notType 4832535411254205808

MojoGrimoire.Comptime.typeOf 12589794044818846812

MojoGrimoire.Comptime.preludeType? 9585822423802630004

MojoGrimoire.Comptime.dynamicError 12617692517360173433

MojoGrimoire.Comptime.compute 5499076844632993478

MojoGrimoire.Comptime.checkerOf 9340969247253369246

MojoGrimoire.Comptime.markedUse 11389480625134654546

MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.use 7470185403791182908

MojoGrimoire.Comptime.construct 2405171770962575543

MojoGrimoire.Comptime.callOf 15738011124465206802
```
