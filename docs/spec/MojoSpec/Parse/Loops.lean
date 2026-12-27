import VersoManual
import MojoGrimoire.Parse.Loops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Traversals" =>

:::moduleDocs
:::

A `for` loop over a range, a list or an array, in terms of simpler steps.

:::readable MojoGrimoire.Parse.borrowedIterator MojoGrimoire.Parse.iteratorOrigin MojoGrimoire.Parse.ForLoop MojoGrimoire.Parse.ForLoop.located MojoGrimoire.Parse.TyEnv.listLoop MojoGrimoire.Parse.valuePieces MojoGrimoire.Parse.TyEnv.cursorLoop MojoGrimoire.Parse.TyEnv.containerLoop MojoGrimoire.Parse.viewWalked
*Traversal.* The source is evaluated in the enclosing scope.
A range supplies its own cursor. A pointer or a number has none, so a loop over
it is `missingMethod`. A list or an array in a place, or a
reference to one, supplies a borrowed iterator. A transfer, a fresh list or
a fresh array supplies an owned traversal. The iterator of an array owns it: an array written out
is made first and then moved into the iterator. A list whose elements lack
`Deinitable` keeps them, and `for var` then needs to copy each.
Each borrowed traversal starts with its own cursor over the length.
It binds a read-only reference at each position, in order from the
chosen end. A change to the element through the list is visible through
that reference. A consuming traversal instead takes the first remaining
element into a fresh slot. Its remaining elements live until the last
use of the traversal. A loop `for x in s` over a view reads its elements and never changes them, also when
the view may, so `x += 1` is `immutablePlace` there. An empty list skips the body. Advancing precedes
the body, so that `continue` reaches the next element.
`for var` binds instead a variable of its own: a copy of a borrowed
element, or the element or the range's value itself. `for ref` binds a
reference to the element at the cursor's position of a borrowed list or
array, counted from the end for `reversed`, which may change where the list, the array or the view may, or a range's value as
a variable. A pointer to a loop variable that is a reference points to the
element, and it can only read it unless the loop is `for ref`. Its origin is
that of the whole list, which is not the origin that `xs[0]` has.
A loop over the codepoints or the bytes of a text binds each as a value that may not
change. A loop over a list of views binds each view, also with `for var`. The views of a list
that no variable holds, such as the words of `s.split()`, have the origin that the type of the list names, and those of a literal, `for w in [a.strip(), b.strip()]`, the origins of all of them.
:::

:::readable MojoGrimoire.Parse.bindsPlace MojoGrimoire.Parse.ForLoop.run
*Rule: when a loop finds the place that it assigns to.* In `for f(i) in range(2)`
the iterator gives values: a range, or what a traversal takes out of a list of its
own. The round finds the place before it asks the iterator for a value, so `f`
is called three times, the last time before the loop finds that nothing is left:
```
while True:
    ref r = f(i)
    if not more:
        break
    r = next
    b
```

That last call can fail, as an index out of bounds does, and it runs before the
`else` of the loop. A `break` in the body skips it. An iterator that gives
references, such as one over a list in a place, is asked first, so the place is
found once for each element. When the iterator always has a next value, there is no test. When the target is a pattern, as in
`for xs[f(i)], k in pairs`, all of its places are found there, in the order of the
text.
:::

:::readable MojoGrimoire.Parse.unusedName MojoGrimoire.Parse.lateName MojoGrimoire.Parse.ownElement MojoGrimoire.Parse.TyEnv.elementName MojoGrimoire.Parse.ForLoop.renamed
*Rule: an element that the body does not read itself.* An element that the loop
owns, whose name no statement of the body reads itself, first exists without
a name and then moves into it. When the body never uses the name, or it is
`_`, the element dies there before the body. An element whose name a
statement reads itself has one move less.
:::

```pins
MojoGrimoire.Parse.lateName 3579568100745761326

MojoGrimoire.Parse.TyEnv.elementName 12958200363821423709

MojoGrimoire.Parse.ForLoop.renamed 9631292520969170247

MojoGrimoire.Parse.unusedName 1584506983479029858

MojoGrimoire.Parse.ownElement 14680033700956005208

MojoGrimoire.Parse.borrowedIterator 16997781901694096574

MojoGrimoire.Parse.iteratorOrigin 16972629898858492988

MojoGrimoire.Parse.ForLoop 4846245756239085431

MojoGrimoire.Parse.TyEnv.listLoop 4836430038037311005

MojoGrimoire.Parse.TyEnv.containerLoop 2745368363473338742

MojoGrimoire.Parse.ForLoop.located 15092962080530210564

MojoGrimoire.Parse.valuePieces 5485697036414942653

MojoGrimoire.Parse.bindsPlace 2534968827495801431

MojoGrimoire.Parse.ForLoop.run 2165100293133041101

MojoGrimoire.Parse.TyEnv.cursorLoop 17291338314297586150

MojoGrimoire.Parse.viewWalked 2881651495823787344
```
