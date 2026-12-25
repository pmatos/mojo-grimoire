import VersoManual
import MojoGrimoire.Parse.PatternTests
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a pattern tests" =>

:::moduleDocs
:::

Once the type of the subject is known, a pattern is a list of tests, read from
left to right, and a list of names with the parts that they stand for.

:::readable MojoGrimoire.Parse.sameNames
*Rule: names of alternatives.* Both sides of `p | q` bind the same names, each
in the same way and to parts of the same type, else the pattern is an
`invalidPattern`. When it binds names, which side matched is remembered, and
decides which parts they stand for. A name for the rest of a list needs `var`
there.
:::

:::readable MojoGrimoire.Parse.literalMeaning MojoGrimoire.Parse.literalAs
*Rule: literals.* A literal pattern `l`, and `== l`, match a value `v` when
`v == l`, with the `==` that the type of `v` has. Two literals that become the
same number of that type, such as `0.5` and `0.50`, are one literal.
:::

:::readable MojoGrimoire.Parse.testing MojoGrimoire.Parse.testingCase MojoGrimoire.Parse.caseTest
*Rule: cases.* `.c`, `E.c` and `U.c(p, q)` match a value of the case `c` whose
held values match the patterns. The parentheses are there exactly when the
type is a `union`. An `Optional` has the cases `some`, which holds its value,
and `none`. There `.some` alone matches too, and says nothing about the value.
A type without cases gives no type for the case `.c(p)`: `caseWithoutType`. There
`.c` alone tests whether the value equals that member of the type, as `.int8` does for
a `DType`. `Bool` has the cases `True` and `False`, and no other member of it or of an
`enum` is a pattern: `.MAX` is an `unknownAttribute` for both.
:::

:::readable MojoGrimoire.Parse.structMismatch MojoGrimoire.Parse.patternTy
*Rule: structs.* `S(x=p, y=q)` matches a value of the struct `S` whose fields
`x` and `y` match, tested in the order written. A field that is left out can
have any value. Naming a field that `S` does not have is an
`unknownAttribute`. The pattern of another type than that of the subject, a
field named twice, and a part without the name of its field are an
`invalidPattern`.
:::

:::readable MojoGrimoire.Parse.patternMeaning MojoGrimoire.Parse.patternMeanings MojoGrimoire.Parse.fieldMeanings MojoGrimoire.Parse.elementMeanings
*Rule: the meaning of a pattern.* The tests of a pattern are those of its
parts, in order, after the one that the pattern itself makes:

- `_` and a name test nothing;
- `== e` and a member such as `c.x` test whether the part equals that value;
- `(p, q)` matches a tuple of as many elements, whose parts are tested in
  order;
- `[p, q]` tests the length and then the elements. It matches also a tuple, whose
  length is known: with fewer elements than patterns the case never matches, and
  no name can stand for the rest of one (`typeMismatch`);
- `p as a` tests `p`, and `a` names the whole part that it is matched with.
:::

:::readable MojoGrimoire.Parse.Matched.refutable MojoGrimoire.Parse.Matched.anyRefutable
*Definition: patterns that can fail.* A pattern is *refutable* when some value of
its type does not match it.
:::

```pins

MojoGrimoire.Parse.sameNames 11722940628588362499

MojoGrimoire.Parse.literalMeaning 17544629665946361788

MojoGrimoire.Parse.testing 12268713697383525951

MojoGrimoire.Parse.testingCase 15197263532349148946

MojoGrimoire.Parse.caseTest 15296066541544672917

MojoGrimoire.Parse.structMismatch 17299385898321070936

MojoGrimoire.Parse.patternTy 15026423680891696961

MojoGrimoire.Parse.fieldMeanings 2858844974364786353

MojoGrimoire.Parse.patternMeaning 11140649080036408254

MojoGrimoire.Parse.patternMeanings 6079298711562428081

MojoGrimoire.Parse.elementMeanings 576678902250370166

MojoGrimoire.Parse.Matched.refutable 17213757675582402820

MojoGrimoire.Parse.Matched.anyRefutable 10794148824274374275

MojoGrimoire.Parse.literalAs 10935202381863371194
```
