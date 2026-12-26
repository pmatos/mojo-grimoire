import VersoManual
import MojoGrimoire.Core.PathText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The text of a path: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.pathRoot MojoGrimoire.Core.pathRest
*Definition: the root of a path.* The root is all of the `/`s at the start when
there are one or two of them, and one `/` when there are more. A path with no `/`
at its start has an empty root. The rest is what follows the root.
:::

:::readable MojoGrimoire.Core.normalNames MojoGrimoire.Core.normalPath
*Rule: the shortest form of a path.* The root stays. After it, empty names and `.`
go away, and `..` takes the name before it away. A `..` with no name before it stays
in a path without a root and goes away after a root. The form of a path with
nothing left is `.`. The files are not looked at, so a link on the way can make
the new path lead elsewhere.
:::

:::readable MojoGrimoire.Core.pathExtension MojoGrimoire.Core.pathStem
*Definition: the extension of a path.* It is the last name from its last dot on.
A name with only dots before that dot, such as `.profile` or `..a`, has none.
:::

:::readable MojoGrimoire.Core.isSpecialVariable MojoGrimoire.Core.withVariables MojoGrimoire.Core.System.expandVariables
*Rule: variables in a path.* `$name` and `${name}` are replaced by the value of
the variable, from left to right, and a value is not looked at again. After a `$`
the name is the longest run of letters, digits and `_`. In braces it is all up to
the `}`, or up to the end when there is none. A name that is not set, or is set to
an empty text, stays as it is written. A `$` before a digit or one of `*#$@!?-` stays
too, together with that character. Such a character after `${` is
outside the subset.
:::

:::readable MojoGrimoire.Core.System.expandHome
*Rule: the home directory in a path.* A `~` at the start is replaced by the value
of `HOME`, when a `/` or nothing follows it. One `/` stands between the value and
the rest of the path, or none if the value ends with one. A `~` with a name after it stays as it is. The run is outside the
subset when `HOME` is empty or not set, since the home directory then comes from
the list of users.
:::

```pins
MojoGrimoire.Core.pathRoot 447072017363678527

MojoGrimoire.Core.pathRest 7047038294143383925

MojoGrimoire.Core.normalNames 14067840234629541170

MojoGrimoire.Core.normalPath 8483712610330832016

MojoGrimoire.Core.pathExtension 13903058630862027993

MojoGrimoire.Core.pathStem 8304474079649579657

MojoGrimoire.Core.isSpecialVariable 9800006066738312322

MojoGrimoire.Core.withVariables 9823132361256096119

MojoGrimoire.Core.System.expandVariables 15772130344170493674

MojoGrimoire.Core.System.expandHome 17545610178649860305
```
