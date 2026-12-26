import VersoManual
import MojoGrimoire.Check.WrittenOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What is no origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.noOriginError
*Rule: what is no origin.* A type, a literal or a function has no origin. Written where an origin is expected, as in
`Pointer[Int, Int]` or `V[3](p)`, it is `typeMismatch`. As an argument of `origin_of`, which takes places, it is
`escapingReference`: `origin_of(3)`. A name that nothing in scope has is `unknownVariable` in both.
:::

:::readable MojoGrimoire.Check.subscripted MojoGrimoire.Check.Subscripted MojoGrimoire.Check.Subscripted.ty MojoGrimoire.Check.subscriptError MojoGrimoire.Check.emptySubscript MojoGrimoire.Check.paramScope
*Rule: a subscript in an origin.* The index in `origin_of(d[k])` must fit the value that is subscripted. A list, an array
and a view need a number. A dictionary needs a key, and a struct of the program what its method `__getitem__` takes, which
may be several arguments, some by their names. Of several such methods the arguments pick the one that is called. The
method has to return a reference, whose origin is then the one written: `origin_of(d[k])` is that of every value of the
dictionary `d`. One that returns a value is `escapingReference`, as is a subscript of a number. A type without the method
is `notAList`. Each element of a tuple is a place of its own, so `origin_of(t[0])` is not `origin_of(t[1])`. A part of a
text, `s[byte=1]`, is a view and not a place, so it is `escapingReference`.
:::

```pins

MojoGrimoire.Check.noOriginError 11399725429777234026

MojoGrimoire.Check.subscripted 1235084368151594949

MojoGrimoire.Check.subscriptError 2419146693184551395

MojoGrimoire.Check.Subscripted 5978917393054907640

MojoGrimoire.Check.Subscripted.ty 3682688751743306911

MojoGrimoire.Check.emptySubscript 6127323947541573758

MojoGrimoire.Check.paramScope 8095413914163532713
```
