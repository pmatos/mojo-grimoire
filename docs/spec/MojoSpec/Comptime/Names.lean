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
code. Reading an expression at compile time gives what it means, and an expression by
itself may be an error. Before the type of an expression is found, the signatures that it needs are read.
:::

:::readable MojoGrimoire.Comptime.sourceStruct? MojoGrimoire.Comptime.declScope MojoGrimoire.Comptime.constMeanings MojoGrimoire.Comptime.declaresName MojoGrimoire.Comptime.constantOf
*Definition: constants and their declarations.* A constant belongs to the
file, to a struct or a trait, or to a block. `comptime a, b = e` declares one
for each part of `e`.
:::

:::readable MojoGrimoire.Comptime.isPlainType MojoGrimoire.Comptime.isBasic MojoGrimoire.Comptime.declaredMeaning MojoGrimoire.Comptime.compute
*Rule: a constant is computed when it is used.* It is computed at most once
for each set of values of the parameters around it, in the scope of its own
declaration. A constant that nothing uses is checked, but not computed. One
that needs its own value is `recursiveStruct`. A constant with a declared type
holds a value of that type, or a type when that is a trait, so
`comptime C: Int = Int` is `typeMismatch`. A parameter in brackets does not
convert: with `[N: Int]`, `comptime K: Bool = N` is `typeMismatch` too.
:::

:::readable MojoGrimoire.Comptime.nestedLimit MojoGrimoire.Comptime.memberKey MojoGrimoire.Comptime.forceOf MojoGrimoire.Comptime.isGiven
*Rule: a constant does not name itself.* A constant with parameters, or of a
struct with parameters, that needs itself with other ones is `recursiveStruct`
too, as in `comptime F[n: Int] = n * F[n - 1]`. A constant may call a function
whose body needs the constant again. It may also need itself through a type that
a parameter stands for: with `comptime C: Int = Self.X.C + 1` in a struct
`B[X: T]`, the `C` of `B[B[A]]` needs that of `B[A]`, and `B` does not name itself.
:::

:::readable MojoGrimoire.Comptime.checkerOf MojoGrimoire.Comptime.force MojoGrimoire.Comptime.markedUse
*Rule: a constant is checked when it is first used.* Its own errors come
before those of the statement that uses it, at the place of the use among what
that statement needs: in `f(zz, N)` the unknown `zz` comes before an error in
the value of `N`. So `comptime A = B` reports the error of `B` before its own.
A constant that is wrong is an error only once, however often it is used.
A constant can be any type, `Never` too: a function that raises such a constant
raises nothing. It can be a type with an origin too: after `comptime T = type_of(p)` the name `T` is
the type of the pointer `p`, with the origin that `p` has.
:::

:::readable MojoGrimoire.Comptime.memberOf MojoGrimoire.Comptime.isMemberName
*Rule: members of types.* In a struct, `Self.k` is the parameter or the
constant `k` of the struct. `P[3].k` is that of the type `P[3]`, and `p.k` that
of the type of the value `p`. A constant that a trait gives a value belongs to
every struct with the trait that gives none of its own.
:::

:::readable MojoGrimoire.Comptime.State.hiddenFrom MojoGrimoire.Comptime.State.nestedSight MojoGrimoire.Comptime.seeing MojoGrimoire.Comptime.State.constantPlace
*Rule: what an expression outside a body sees.* The value of a constant, a default value and a type at file scope find the
members of the extensions that their file sees. In a function that is declared in another one, they find those that
the outer one sees.
:::

:::readable MojoGrimoire.Comptime.unknownIn MojoGrimoire.Comptime.notType
*Rule: no type where a type is expected.* What stands in the place of a type and
is none is `typeMismatch`, but a name that nothing declares is
`unknownVariable`, also inside the type of a function, `def(Nope) -> Int`.
:::

:::readable MojoGrimoire.Comptime.typeOf MojoGrimoire.Comptime.dynamicError
*Definition: variables in compile-time code.* A variable of the running
program has no value at compile time, so using one there is `valueAsType`, or
the error of its type. The name of a type of the prelude, such as `Int` or
`NoneType`, names that type there too.
:::

:::readable MojoGrimoire.Comptime.declares
*Definition: declared names.* A struct or a function that stands for one with
arguments, such as `B[X]`, is not one that the program declares: its body is
checked where the program writes it. The body of a trait's default method is
one that the program writes.
:::

:::readable MojoGrimoire.Comptime.traitMethodMarkers
*Rule: markers in a trait.* The markers `/` and `*` of a trait's method hold for a
call through a type parameter that has the trait.
:::

:::readable MojoGrimoire.Comptime.traitError?
*Rule: the error of a constant that is a function type.* A name in it that nothing declares is `unknownVariable`, also
where nothing uses the constant.
:::

```pins
MojoGrimoire.Comptime.isPlainType 9481613131335148780

MojoGrimoire.Comptime.isBasic 6723348988203480327

MojoGrimoire.Comptime.Reader 13875946631357960932

MojoGrimoire.Comptime.sourceStruct? 9385721607632723159

MojoGrimoire.Comptime.declScope 9991891437438598929

MojoGrimoire.Comptime.constMeanings 7908932057064737105

MojoGrimoire.Comptime.constantOf 14427650122633526042

MojoGrimoire.Comptime.declaresName 1963920748635616538

MojoGrimoire.Comptime.force 8457803810505065450

MojoGrimoire.Comptime.memberOf 16028227444949239675

MojoGrimoire.Comptime.isMemberName 715303134459108059

MojoGrimoire.Comptime.unknownIn 9750710948695645217

MojoGrimoire.Comptime.notType 4433336072651923507

MojoGrimoire.Comptime.typeOf 12589794044818846812

MojoGrimoire.Comptime.dynamicError 12617692517360173433

MojoGrimoire.Comptime.declares 13726360160183679051

MojoGrimoire.Comptime.traitMethodMarkers 15020463230487789387

MojoGrimoire.Comptime.memberKey 13573109357443811778

MojoGrimoire.Comptime.forceOf 8211945508216084212

MojoGrimoire.Comptime.compute 1872923467671664553

MojoGrimoire.Comptime.checkerOf 5867721180809704521

MojoGrimoire.Comptime.markedUse 11389480625134654546

MojoGrimoire.Comptime.nestedLimit 6020195918978852370

MojoGrimoire.Comptime.declaredMeaning 13008362897799805142

MojoGrimoire.Comptime.isGiven 15779551801077839283

MojoGrimoire.Comptime.State.hiddenFrom 9657941552299622411

MojoGrimoire.Comptime.State.nestedSight 3830979797541197215

MojoGrimoire.Comptime.seeing 8470793841358516674

MojoGrimoire.Comptime.State.constantPlace 13891336326144690342

MojoGrimoire.Comptime.traitError? 10757799704277178163
```
