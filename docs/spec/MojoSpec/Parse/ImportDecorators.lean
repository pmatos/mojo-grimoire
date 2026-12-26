import VersoManual
import MojoGrimoire.Parse.ImportDecorators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Decorators before an import: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.notRecursive MojoGrimoire.Parse.severalArguments MojoGrimoire.Parse.renamesImported MojoGrimoire.Parse.importDecoratorError
*Rule: decorators before an import.* Before a `from` import may stand `@stable(recursive=True)` and
`@__doc_inline`. Neither may stand before a star import, or before one that gives a name another one:
`x as y` is an error, and `x as x` is none. No decorator may stand before an `import`.

`@stable(recursive=e)` with one argument other than `True` is an `invalidDecorator`. Every other
error here is a syntax error. What is wrong with the import is an error on its line, and what is
wrong with the decorator one on the line of the decorator.
:::

:::readable MojoGrimoire.Parse.leadingDecorators MojoGrimoire.Parse.withoutImportDecorators
*Rule: imports without their decorators.* This holds wherever an import may stand, at file scope and
in a function. An import can have several decorators, each on a line of its own. The first one that
is wrong gives the error, and if none is, the program means what it means without them.
:::

```pins
MojoGrimoire.Parse.notRecursive 4257506086966412260

MojoGrimoire.Parse.severalArguments 7265726970178802613

MojoGrimoire.Parse.renamesImported 16134188361139035345

MojoGrimoire.Parse.importDecoratorError 10316758812721578571

MojoGrimoire.Parse.leadingDecorators 1395439268089172243

MojoGrimoire.Parse.withoutImportDecorators 15038636307722068483
```
