import VersoManual
import MojoGrimoire.Check.DictVisits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over a dictionary" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.startVisit
*Rule: the start of a loop ends references.* The start of a loop over a dictionary, its keys, values or items, or over a
deque, is a call that is given a pointer to the whole collection. When the collection can change there, that call
ends each reference, pointer and view into it, as such a call does for a list:

```
ref r = d[1]
for k in d:
    print(k)
print(r)
```

Here `print(r)` is an `invalidatedReference`, also when the loop has no round, and so is a use of $`r` in the
loop. It is none when $`d` is a `read` parameter or is reached through a pointer that only reads. The variable
of the loop has the origin of $`d` (`loopedOver?`), so it stays valid when a loop over $`d` starts inside, or when
$`d` changes there. What the variable holds, such as `x[0]` for a list $`x`, does not.
:::

```pins
MojoGrimoire.Check.startVisit 5236173135905942922
```
