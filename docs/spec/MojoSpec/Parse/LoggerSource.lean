import VersoManual
import MojoGrimoire.Parse.LoggerSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The logger: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.logLevels MojoGrimoire.Parse.levelSource
*Rule: `Level`.* A level is a number. The seven names above stand for levels, in
lower case and in upper case, and levels compare as their numbers do. A level
prints as its name, and `repr` gives its number. `v.color()` is the color of its messages
on a terminal, which prints as nothing elsewhere.
:::

:::readable MojoGrimoire.Parse.loggerSource MojoGrimoire.Parse.logMethod
*Rule: `Logger`.* `Logger[v]()` writes the messages of level `v` and above, and
one of level `notset`, the default, writes none:

```
from std.logger import Level, Logger

def main():
    var log = Logger[Level.info]()
    log.info("size", 3)
    log.debug("not written")
```

This prints `info::: size 3`. A message is what `print` writes for the same values, `sep`
and `end`, after a head: the `prefix` of the logger, or the name of the level and
`:::` when that is empty. It goes to standard output, or to the descriptor `fd`.

The values may be those of a parameter `*values`, passed on with `*`. The values of a
message that is not written are computed all the same. Only their `write_to` does not run.

`critical` ends the program after its message, whatever the level. That end, and
the place of the call that `source_location=True` writes, have no meaning here.
:::

```pins
MojoGrimoire.Parse.logLevels 2144842813994768486

MojoGrimoire.Parse.levelSource 17436342571636540914

MojoGrimoire.Parse.loggerSource 12244626301103914606

MojoGrimoire.Parse.logMethod 2550665282645092222
```
