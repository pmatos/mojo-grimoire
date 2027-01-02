import VersoManual
import MojoGrimoire.Check.FnTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types: readable blocks" =>

:::moduleDocs
:::

A function of the program named where a value is expected is a value of
a function type, `def(P, …) thin [raises [E]] -> T`. Any such value converts
to a function type that differs from its own only in the names of its
parameters; a function's name converts further, to a type that differs in
what a caller may do with it.

:::readable MojoGrimoire.Check.funTy MojoGrimoire.Check.givenByArgument? MojoGrimoire.Check.unnamedOrigin MojoGrimoire.Check.functionTy MojoGrimoire.Check.valuesOf MojoGrimoire.Check.fnParamList MojoGrimoire.Check.fnSig MojoGrimoire.Check.Ty.sizeOf_pos
*Definition: the type of a function value.* The type of the function `f`
used as a value has `f`'s parameters, but an `out` one, each with its
name, convention, type, kind and default value, then `f`'s result, which an `out` parameter
gives when there is one, and `f`'s effect with the type of its errors. A method `S.m` used as a value has the names, the
kinds and the default values of the parameters of `m`, `self` included. An origin that `f` leaves to its caller has no name in the type, `ImmSpan[T, _]`, and neither has one in brackets, `def f[o: Origin](p: Pointer[T, o])`, when it is the only one there, stands in one place and comes before every origin with no name. Where `f` returns a reference, the result says into which places
(`functionTy`), but not that of a function with a `ref` parameter. Where a type is expected of the name of several
functions, it may be each one whose type converts to that type (`valuesOf`), and must be just one. A value of a function
type is called with the parameters of its type, where a parameter written
with no name has the empty name, and the call gives a value of the
type's result, never a reference. Every type is larger than nothing, so a
call of a value is larger than its callee and its arguments.
:::

:::readable MojoGrimoire.Check.sameShape MojoGrimoire.Check.paramsSameShape
*Definition: types of the same shape.* Two types have the same shape when
they are the same but for the names of the parameters of the function
types inside them, where a keyword-only parameter must have the name of the
other's. This comparison follows function parameters and
results. When binding a place, it also follows list and array element
types at every depth. Arrays must have equal lengths. For conversions,
collections require identical element types, including parameter names.
:::

:::readable MojoGrimoire.Check.convAccepts MojoGrimoire.Check.fnParamsConvert MojoGrimoire.Check.nameConverts
*Definition: conversion of a function's name.* A function named as a
value, of the function type $`a`, converts to the function type $`e` when
both have as many parameters, each of the same shape as the other's, of a name
that agrees with the other's where either is keyword-only, whatever their
markers and default values, with
a convention that takes what the other's is given: the same convention,
or `read` for any, since a function that reads a parameter may also be
given one that the caller moves or lends mutably. The results have the
same shape, and a function that does not raise converts to a type that
may raise, never the other way round. The type of the errors must be the same, and
`raises Never` is a type of errors like any other here: a function declared so does
not convert to the type of one without `raises`. A function with the conventions of C
converts only to a type with the same conventions, and no other function
converts to such a type.
:::

:::readable MojoGrimoire.Check.paramsRenamed MojoGrimoire.Check.fnConverts MojoGrimoire.Check.converts MojoGrimoire.Check.implicitlyFits MojoGrimoire.Check.viewConverts
*Definition: conversion of function values.* Any value of a function type
converts to a function type that differs only in the names of its own
parameters: the conventions, the parameter types, the result and the
effect are the same, and a function type inside a parameter or the
result keeps its parameter names. So a value of type
`def(x: Int) thin -> Int` converts to `def(Int) thin -> Int`, but one of
type `def(f: def(x: Int) thin -> Int) thin -> Int` does not convert to
`def(def(Int) thin -> Int) thin -> Int`. No type that is not a function
type converts so. A value converts to its parameter's type when it
converts so, or when it is a quoted literal and the type is `String`
(`converts`). A value fits a type that is its own, one that its
function's name converts to (`nameConverts`), or one it converts to
(`implicitlyFits`).
A view has the type of any view of elements of the same type. Whether it can
be passed as one that changes them is a rule of its own.
A pointer converts as the section on conversions of pointers says.
:::

:::readable MojoGrimoire.Check.fnConverts_of_notFn MojoGrimoire.Check.fnConverts_int MojoGrimoire.Check.fnConverts_bool MojoGrimoire.Check.fnConverts_list
*Fact: only function types convert.* A type that is not a function type
converts to none, and no type converts to `Int`, `Bool` or a list as a
function type does.
:::

:::readable MojoGrimoire.Check.fixedOrigins
*Rule: origins in brackets.* `def f[o: ImmOrigin](ref[o] s: S)` says that its argument may not be changed, and
`MutOrigin` that it must be mutable. As a value `f` has a type of its own, which converts to no type
that a program writes.
:::

:::readable MojoGrimoire.Check.constantConverts
*Rule: constants that are functions.* `comptime h: def(ref s: S) thin -> Int = f` takes each `f` whose name
converts to the type. If the type returns a reference, the one that `f` returns must point into the
places that the type names.
:::

```pins
MojoGrimoire.Check.funTy 448367370224193875

MojoGrimoire.Check.fnParamList 17088281287105324179

MojoGrimoire.Check.fnSig 14596537994582197967

MojoGrimoire.Check.sameShape 7075873788415259058

MojoGrimoire.Check.paramsSameShape 912197420664187969

MojoGrimoire.Check.convAccepts 1786276331656232139

MojoGrimoire.Check.fnParamsConvert 16336728071945060020

MojoGrimoire.Check.fnConverts 5380705042433383725

MojoGrimoire.Check.fnConverts_of_notFn 13373561965027001978

MojoGrimoire.Check.fnConverts_int 8995305413423217931

MojoGrimoire.Check.fnConverts_bool 11785859533241793243

MojoGrimoire.Check.fnConverts_list 6285256172661045789

MojoGrimoire.Check.Ty.sizeOf_pos 17825115947257144527

MojoGrimoire.Check.nameConverts 13230853922549190200

MojoGrimoire.Check.paramsRenamed 2224136646645580364

MojoGrimoire.Check.converts 2004714118527678918

MojoGrimoire.Check.implicitlyFits 9236775379614201571

MojoGrimoire.Check.viewConverts 8589682530174220722

MojoGrimoire.Check.functionTy 13687136922334212124

MojoGrimoire.Check.fixedOrigins 2019361007519518866

MojoGrimoire.Check.constantConverts 15285050262361698757

MojoGrimoire.Check.unnamedOrigin 4237759095166213926

MojoGrimoire.Check.valuesOf 12738791125643383886

MojoGrimoire.Check.givenByArgument? 7635328881768987461
```
