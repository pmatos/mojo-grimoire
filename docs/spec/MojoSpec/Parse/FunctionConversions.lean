import VersoManual
import MojoGrimoire.Parse.FunctionConversions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conversions of functions that take any number of arguments: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Parse.FnParams.unnamedPacks MojoGrimoire.Parse.packType
*Definition: what tells the types apart.* The name of `*xs` is no part of such a type. That of `**k` is.
:::

:::readable MojoGrimoire.Parse.FunctionConversion MojoGrimoire.Parse.FunctionConversion.parameter MojoGrimoire.Parse.packConv? MojoGrimoire.Parse.Ty.namesMany MojoGrimoire.Parse.FnParams.nameMany MojoGrimoire.Parse.holdsMany MojoGrimoire.Parse.callsConvert MojoGrimoire.Parse.conversion? MojoGrimoire.Parse.typeConverts
*Rule: conversion.* Every value of such a type converts to a type that differs only in the names of `*xs` and of
parameters that also take an argument by position, or that has fewer default values. The name of a
function converts further: to a type that adds `raises`, that names `**k` otherwise, that has `mut` or `var` where
the function only reads its parameter, or into whose result the reference that the function returns converts. A
variable that holds the function does not, which is an error of the types. A function that returns a reference
converts to no type whose result is a reference and that adds `raises`: the program is wrong.

A type with `*xs` takes part in that further conversion only where the convention of `*xs` is the same, and then
the program is wrong: the function would get all the arguments for `*xs` as one value. That is an error of the types,
or, where `*xs` may be changed, of a value that cannot change:

```
def count(first: Int, *rest: Int) -> Int: ...
def name(var **fields: Int) -> Int: ...

var f: def(x: Int, *xs: Int) thin -> Int = count
var g: def(x: Int, *xs: Int) raises thin -> Int = count  # error
var h: def(var **keys: Int) raises thin -> Int = name
var i = name
h = i  # error: a variable
```

A type that names a type of functions with `*xs`, in a parameter or its result, is the same as no other. So a
function with the parameter `g: def(*Int) thin -> Int` converts to its own type written out only by its name, and one
with the parameter `*fs: def(*Int) thin -> Int` does not. Where the type names them inside a list or another collection,
as `gs: List[def(*Int) thin -> Int]` does, that conversion too makes the program wrong.
:::

```pins
MojoGrimoire.Parse.FnParams.unnamedPacks 9742329228439265956

MojoGrimoire.Parse.packType 742995659803413602

MojoGrimoire.Parse.FunctionConversion 13613963666074888913

MojoGrimoire.Parse.FunctionConversion.parameter 3231829369079795048

MojoGrimoire.Parse.packConv? 6660406599642099598

MojoGrimoire.Parse.holdsMany 13374557945389911801

MojoGrimoire.Parse.conversion? 4650242563703914449

MojoGrimoire.Parse.typeConverts 2333133643585027450

MojoGrimoire.Parse.Ty.namesMany 3591789535235144269

MojoGrimoire.Parse.FnParams.nameMany 14354281530144338760

MojoGrimoire.Parse.callsConvert 10571652431309739086
```
