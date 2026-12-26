import VersoManual
import MojoGrimoire.Parse.PointerTemps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that a returned pointer may point to" =>

:::moduleDocs
:::

A function can return a pointer to its argument. When the caller passes a value
that no variable holds, that value lives as long as the pointer is used.

:::readable MojoGrimoire.Parse.givesPointers MojoGrimoire.Parse.TyEnv.madePart? MojoGrimoire.Parse.TyEnv.madePlace MojoGrimoire.Parse.TyEnv.madeLate MojoGrimoire.Parse.TyEnv.walkedValues MojoGrimoire.Parse.unseen MojoGrimoire.Parse.TyEnv.cutsValue MojoGrimoire.Parse.TyEnv.pointedValues MojoGrimoire.Parse.TyEnv.pointsToValue
*Definition: values that a pointer may outlast.* These are the arguments that
no variable holds and that the origin of the result names. The result may be a view too. An argument passed
to a `var` parameter is none of them, since the call takes it over. A view that is
passed to one still shows the value that it is made of.
A subscript of a struct whose getter gives a value, as in `f(h[4])`, is such an
argument, and so is a part of it, as `h[4].w`. When the getter gives a
reference, `h[4]` is a part of `h`, and the pointer points into `h`.
An iterator points to what it only reads: the dictionary $`d` of `d.values()` and the list $`e` of `cycle(e)` are such values.
So is an iterator that `zip` copies by `copy()`.
The views in a list point to the text that `split` or `splitlines` has cut: in `var x = f().name.split()`, the value of
`f()` lives as long as $`x`, and in `Path("a/b").parts()` the path does.
:::

:::readable MojoGrimoire.Parse.TyEnv.viewedValue?
*Definition: values that a view shows.* In `V(Span([1, 2]))` no variable holds the
list that the view shows. The list is the value that lives on, not the view.
The same holds for a slice of such a list and for a list that is passed where
a view is expected.
:::

:::readable MojoGrimoire.Parse.keptPointer MojoGrimoire.Parse.keptTy
*Rule: a hidden variable for the value.* A hidden variable, declared before the
statement, holds such a value. It is destroyed after the last use of the
pointer. The arguments to its left are evaluated before it.
A pointer made to such a value, as in `Pointer(to=T(1))` or `Pointer(to=h[4])`, can only read it.
:::

:::readable MojoGrimoire.Parse.TyEnv.receivesRef MojoGrimoire.Parse.TyEnv.readingValue
*Rule: only reading.* Through a pointer to a `ref` parameter, a value that no
variable holds can only be read, also when the parameter is the receiver, as in `K().v()`. The same is true when the
call gives a view, or a struct that holds the pointer.
:::

```pins
MojoGrimoire.Parse.TyEnv.cutsValue 9231890065827667939

MojoGrimoire.Parse.givesPointers 2392092721015440996

MojoGrimoire.Parse.TyEnv.madePart? 12203537413224613826

MojoGrimoire.Parse.TyEnv.madeLate 15934186317332432902

MojoGrimoire.Parse.TyEnv.madePlace 17601480462341892522

MojoGrimoire.Parse.TyEnv.pointedValues 6144021885796920087

MojoGrimoire.Parse.TyEnv.pointsToValue 171037313182343061

MojoGrimoire.Parse.keptPointer 2808789995957390828

MojoGrimoire.Parse.keptTy 11312744150730369686

MojoGrimoire.Parse.TyEnv.readingValue 1428834404341498546

MojoGrimoire.Parse.TyEnv.viewedValue? 14643826568154237585

MojoGrimoire.Parse.TyEnv.walkedValues 17948184373043635739

MojoGrimoire.Parse.unseen 7510814479473204476

MojoGrimoire.Parse.TyEnv.receivesRef 11174700789789524741
```
