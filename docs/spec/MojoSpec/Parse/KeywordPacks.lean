import VersoManual
import MojoGrimoire.Parse.KeywordPacks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions that take arguments by other names: readable blocks" =>

:::moduleDocs
:::

What a function with `var **k: X` is, and which copies of it a program has.

:::readable MojoGrimoire.Parse.keywordsTy MojoGrimoire.Parse.keywordsParam? MojoGrimoire.Parse.takingDictionary
*Rule: a whole dictionary.* In the body, `k` is a dictionary `StringDict[X]` that the
function owns. The call `f(**d^)` gives it one. Such a type is not copied implicitly, so
`f(**d)` is `implicitCopyUnavailable`.
:::

:::readable MojoGrimoire.Parse.withKeys
*Rule: arguments by other names.* The call evaluates and converts them as it does others,
copies a place and takes any other value. The function then begins by moving each of them
into the dictionary, in the order of the text, with its name as the key:

```
def f(var **k: Int):
    print(k)

f(b=1, a=2)  # {b: 1, a: 2}
f()          # {}
```

A dictionary that nothing uses dies at the start, before the parameters to its left.
:::

:::readable MojoGrimoire.Parse.markersKey MojoGrimoire.Parse.PackDecl.keyLists MojoGrimoire.Parse.PackDecl.keyedName MojoGrimoire.Parse.keywordDecls MojoGrimoire.Parse.withKeywords
*Notation: the copies.* A program has a copy of the function for each list of names that a
call of its name gives to `**k`. The function that takes the dictionary keeps the name of
the declaration, and stands for it among overloads and in traits.
:::

:::readable MojoGrimoire.Parse.wrappedPlace MojoGrimoire.Parse.wrappedUses
*Rule: the dictionary inside `**k`.* `k._dict` is the dictionary that holds the arguments, and `k._insert(x, v)`
stores a pair as `k[x] = v` does.
:::

```pins
MojoGrimoire.Parse.keywordsTy 12544995374715113629

MojoGrimoire.Parse.keywordsParam? 13672637726073136469

MojoGrimoire.Parse.takingDictionary 8592369133317817881

MojoGrimoire.Parse.withKeys 15073465721194511678

MojoGrimoire.Parse.markersKey 9532770047037941446

MojoGrimoire.Parse.PackDecl.keyLists 18354269969393607125

MojoGrimoire.Parse.PackDecl.keyedName 13617782218947993775

MojoGrimoire.Parse.keywordDecls 3070445958884665688

MojoGrimoire.Parse.withKeywords 17360153978602814834

MojoGrimoire.Parse.wrappedPlace 11896759510561624827

MojoGrimoire.Parse.wrappedUses 17517809256578573913
```
