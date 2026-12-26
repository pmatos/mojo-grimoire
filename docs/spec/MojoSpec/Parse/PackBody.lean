import VersoManual
import MojoGrimoire.Parse.PackBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The body of a function with any number of arguments: readable blocks" =>

:::moduleDocs
:::

What `xs` means in the body of a function with `*xs: X`.

:::readable MojoGrimoire.Parse.PackDecl MojoGrimoire.Parse.PackDecl.called MojoGrimoire.Parse.PackDecl.before MojoGrimoire.Parse.PackDecl.pack MojoGrimoire.Parse.PackDecl.takes MojoGrimoire.Parse.Pack MojoGrimoire.Parse.Pack.name MojoGrimoire.Parse.Pack.places MojoGrimoire.Parse.Pack.elem MojoGrimoire.Parse.Pack.bare MojoGrimoire.Parse.Pack.source MojoGrimoire.Parse.namedIn
*Notation: a copy and its parameters.* The body of the copy for $`n` arguments
names them by `xs`, and by each other name that `ref ys = xs` or, for a
`var *xs`, `var ys = xs^` gives it.
:::

:::readable MojoGrimoire.Parse.packStruct MojoGrimoire.Parse.packValue MojoGrimoire.Parse.packPlace MojoGrimoire.Parse.refusal
*Rule: `xs` as a value.* `xs` has the type `VariadicList[X]`. It has no methods
but `__len__` and `__getitem__`, is not copied, and cannot be an argument. Only a
`var *xs` belongs to the function: `xs^` is otherwise `transferFromBorrowed`.
:::

:::readable MojoGrimoire.Parse.packIndex MojoGrimoire.Parse.Pack.place MojoGrimoire.Parse.Pack.expr
*Rule: elements and length.* `len(xs)` is $`n`. `xs[i]` is a place, for an index
of the type `Int` and no other. With `mut *xs` or `var *xs` it can be changed. An
index below 0 or from $`n` on stops the program when it runs, even one that is a
literal.
:::

:::readable MojoGrimoire.Parse.Pack.text MojoGrimoire.Parse.Pack.shown
*Rule: `xs` as text.* When `X` is `Writable`, `print(xs)` and `String(xs)` write
`xs` as a tuple, `(1, 2)`, and `repr(xs)` as `VariadicList[Int]((Int(1), Int(2)))`.
:::

:::readable MojoGrimoire.Parse.Pack.block MojoGrimoire.Parse.Pack.loopBody MojoGrimoire.Parse.unusedBefore
*Rule: loops and uses.* `for x in xs` and `for ref x in xs` refer to each element
in turn, and `for var x in xs` copies it. Only `ref x` of a `mut *xs` or a
`var *xs` can change the element. `_ = xs^` and `for x in xs^` use a `var *xs`
and leave its elements where they are. The elements of a `var *xs` live until the
last use of `xs`, and then die together, the last one first, whatever their type
is. If nothing uses them, they die at the start, before the parameters that stand
before `*xs`:

```
def f(var *xs: A):
    print(xs[0].n)
    print(xs[1].n)  # both die after this
    print("end")
```
:::

:::readable MojoGrimoire.Parse.misusedUnpack MojoGrimoire.Parse.unpackIn MojoGrimoire.Parse.Pack.spread MojoGrimoire.Parse.Pack.unpacked MojoGrimoire.Parse.unpacked? MojoGrimoire.Parse.severalOf MojoGrimoire.Parse.calledIn MojoGrimoire.Parse.unpackFits MojoGrimoire.Parse.PackDecl.copyCallee MojoGrimoire.Parse.PackDecl.besideFixed MojoGrimoire.Parse.unpackCallee MojoGrimoire.Parse.listInitWith
*Rule: `*e` in a call.* `g(*xs)` gives all the elements of `xs` to the `*ys` of
`g`, which must have the convention and the type of `*xs`; any other `e` there is
a `typeMismatch`. Fixed parameters before `*ys` take the arguments before `*xs`,
and those after it take theirs by keyword. `*e` for a fixed parameter, beside
other arguments for `*ys`, or in a call of a function that takes no `*ys`, is
`badUnpack`, and `noMatchingInit` when several declarations have the name, for a
construction and for a function of the library, `List[Int](*xs)`. Errors in the
arguments come first. Of several declarations only those with a `*ys` can take
`*xs`, however many elements it has:

```
def g(a: Int): ...
def g(*a: Int): ...

def f(*xs: Int):
    g(*xs)  # the second g, also for one element
```
:::

:::readable MojoGrimoire.Parse.Pack.called MojoGrimoire.Parse.Pack.clause
*Rule: comprehensions over the arguments.* `[f(x) for x in xs]`, where `xs` are all arguments for `*xs`, goes through
them in order. `x` refers to the argument, which is not copied. `xs^.consume_elements(g)` calls `g` with
each index and argument, which `g` then owns.
:::

```pins
MojoGrimoire.Parse.PackDecl 7590138974035245119

MojoGrimoire.Parse.PackDecl.called 6317622741406697767

MojoGrimoire.Parse.PackDecl.before 14542294492288192252

MojoGrimoire.Parse.PackDecl.pack 11740710405058279064

MojoGrimoire.Parse.PackDecl.takes 217454128394012998

MojoGrimoire.Parse.Pack 3270706005996978557

MojoGrimoire.Parse.Pack.name 924417902326970479

MojoGrimoire.Parse.Pack.places 18352849868480713010

MojoGrimoire.Parse.Pack.elem 14985178802434148078

MojoGrimoire.Parse.Pack.bare 7604380338969451564

MojoGrimoire.Parse.Pack.source 16160082543015293290

MojoGrimoire.Parse.namedIn 15937937023061024127

MojoGrimoire.Parse.packStruct 13201322806964930808

MojoGrimoire.Parse.packValue 1477779982617211232

MojoGrimoire.Parse.packPlace 5175242705484011660

MojoGrimoire.Parse.refusal 11013587921870798304

MojoGrimoire.Parse.packIndex 10184420716318984250

MojoGrimoire.Parse.Pack.place 13274713902553082620

MojoGrimoire.Parse.Pack.expr 701045994175883696

MojoGrimoire.Parse.Pack.text 13437257566792005959

MojoGrimoire.Parse.Pack.shown 16708129045228172619

MojoGrimoire.Parse.Pack.block 5218528440912262655

MojoGrimoire.Parse.Pack.loopBody 17357189404834547491

MojoGrimoire.Parse.misusedUnpack 12579101947574886486

MojoGrimoire.Parse.unpackIn 11082691381916936485

MojoGrimoire.Parse.Pack.spread 6512710186919364107

MojoGrimoire.Parse.Pack.unpacked 14724763090679891079

MojoGrimoire.Parse.unusedBefore 897724848179013142

MojoGrimoire.Parse.unpacked? 17894974584937196359

MojoGrimoire.Parse.severalOf 14505903178312178159

MojoGrimoire.Parse.calledIn 7058671558154927751

MojoGrimoire.Parse.unpackFits 13269064970856789482

MojoGrimoire.Parse.PackDecl.copyCallee 17545387370372326178

MojoGrimoire.Parse.PackDecl.besideFixed 15830194596579150102

MojoGrimoire.Parse.unpackCallee 13600727816182158785

MojoGrimoire.Parse.listInitWith 11054416294290228294

MojoGrimoire.Parse.Pack.called 14705376603690608248

MojoGrimoire.Parse.Pack.clause 9528288745809548068
```
