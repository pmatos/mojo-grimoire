import VersoManual
import MojoGrimoire.Parse.SortClosures
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Sorting by a function with captures" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.closureSortSource MojoGrimoire.Parse.closureSort
*Rule: `sort` by a function with captures.* It has the steps of the section on sorting, for a
list, an array or a view that can change, and `sort[stable=True]` keeps the order of equal
elements. The function reads two elements, gives a `Bool`
and does not raise. Any other call is `noMatchingInit`.

```
def main():
    var xs: List[Int] = [3, 1, 2]
    var k = 2
    sort(xs, lambda (a: Int, b: Int) {k} -> Bool: abs(a - k) < abs(b - k))
    print(xs)
```

This prints `[2, 3, 1]`.
:::

:::readable MojoGrimoire.Parse.closureSorts MojoGrimoire.Parse.closureSortCall MojoGrimoire.Parse.sortsByClosure MojoGrimoire.Parse.hasCaptures MojoGrimoire.Parse.capturesAs
*Definition: the calls that this rule is for.* They are those whose second argument is a
`lambda` with captures, or the name of a `def` with captures.
:::

```pins
MojoGrimoire.Parse.closureSortSource 8727758270115198082

MojoGrimoire.Parse.closureSort 6191246247918705089

MojoGrimoire.Parse.closureSorts 3367844812457854208

MojoGrimoire.Parse.closureSortCall 5263677979767345086

MojoGrimoire.Parse.sortsByClosure 1894003681400305323

MojoGrimoire.Parse.hasCaptures 17673173311520363720

MojoGrimoire.Parse.capturesAs 11476457319228409512
```
