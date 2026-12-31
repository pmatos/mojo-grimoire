import VersoManual
import MojoGrimoire.Comptime.Inferred
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What arguments tell of parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.holdsFunction MojoGrimoire.Comptime.inferFrom
*Rule: arguments tell parameters.* The arguments of a call are taken in order, each
with the type of the parameter that it fills, and each tells what its type tells.
For `*a: *Ts`, each argument gives `*Ts` one more type. An argument that is an error
comes before `None` that lacks a trait. A call that is an error, and so has no type to tell, gives
the error of its own. Not so `{}` and `{v=1}`, whose type is that of the parameter: the
other arguments determine it.

A function given by its name has a type of its own, which has the traits that describe
its calls. So two different functions are `typeMismatch` for two parameters of one
type `G: def(Int) -> Int`, and so is a variable that holds a function: its type is a
function type, which many functions share (`boundConversionError?`).
:::

:::readable MojoGrimoire.Comptime.matchConverted MojoGrimoire.Comptime.matchOrConvert MojoGrimoire.Comptime.givenTy
*Rule: conversion to an open type.* An argument whose own type tells nothing may
convert, when that determines all that is open: `3` to an `Optional`, `[1, 2]` to
a `SIMD[_, 2]`, a `Deque` or a `LinkedList`, `[4]` to a `Scalar`, and any value by an `@implicit` initializer of the struct.
For an `Optional`, `{3}` tells that it holds an `Int`: the braces hold the argument of its
initializer and are no set.
:::

:::readable MojoGrimoire.Comptime.inferDefaults MojoGrimoire.Comptime.toldByDefault MojoGrimoire.Comptime.namesParameter
*Rule: inference from default values.* A parameter in brackets that neither the
brackets nor the arguments of the call fix takes what the type of a default
value that the call uses tells: with `def f[X: Copyable](a: X = 5)`, the call
`f()` has `X` equal to `Int`, and `f("a")` has `String`. A default value that
names a parameter that is still open, such as `X()` or `Scalar[dtype].MAX`, tells nothing. It may name one
that is known: with `def f[n: Int, X: Copyable](a: X = n + 1)`, the call `f[3]()` has `X` equal to `Int`. A word
in a text, a member after a `.` and the name of an argument name no parameter. For `a: IntLiteral = 5` it is
the literal itself.
:::

:::readable MojoGrimoire.Comptime.severalNamed?
*Definition: an argument that names several functions.* It is the name of more than one
function of the program, or `S.f` for more than one static method `f` of `S`, of which none was chosen
for an open type.
:::

:::readable MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.heldInBraces? MojoGrimoire.Comptime.matchBraces
*Rule: what braces tell of parameters.* With `def f[T: Writable & Copyable](b: Box[T])`, the call `f({1})` finds `T` from
the arguments of the first initializer of `Box` that the braces fill. For an `Optional[T]` the one value
gives `T`, and several are `noMatchingInit`. For a `Set[T]` the elements do.
:::

:::readable MojoGrimoire.Comptime.inferCall
*Rule: default values that tell.* An argument that a call leaves out tells of the parameters in brackets by its
default value: `def f[X: Writable](a: X = 5)` runs with `X` as `Int` for `f()`. Arguments and
default values tell in the order of the parameters.
:::

```pins
MojoGrimoire.Comptime.namesParameter 10985869411159153200

MojoGrimoire.Comptime.toldByDefault 14203625878451470572

MojoGrimoire.Comptime.matchConverted 18300958310086966932

MojoGrimoire.Comptime.matchOrConvert 16603922503265043208

MojoGrimoire.Comptime.inferFrom 11753593587281974329

MojoGrimoire.Comptime.inferDefaults 15911828992667388706

MojoGrimoire.Comptime.severalNamed? 13150563740012141447

MojoGrimoire.Comptime.holdsFunction 15721065333476300007

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.heldInBraces? 2095123530075028586

MojoGrimoire.Comptime.matchBraces 15915514725556636219

MojoGrimoire.Comptime.inferCall 3364087435751269871

MojoGrimoire.Comptime.givenTy 1948781189016271621
```
