import VersoManual
import MojoGrimoire.Parse.SystemSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Changing files, and the output streams" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.osSources
*Rule: the functions of `std.os`.* Each takes a `Path`, to which a `String`
converts, and raises an `IOError` when the operation fails. `unlink` is `remove`. `makedirs`
makes the directories on the way too. With `exist_ok=True` a directory that is
there already is no error. `removedirs` removes the directory, which must be
empty, and then those around it, until one is not empty. The argument `mode` is
the rights to a new directory, and not to those on the way to it.
:::

:::readable MojoGrimoire.Parse.osPathSources MojoGrimoire.Parse.bindJoin
*Rule: the functions of `std.os.path`.* `exists`, `isfile` and `isdir` ask what a
path leads to, and never raise. `split` gives what stands before the last name
of a path and that name, which `dirname` and `basename` give alone. `join` puts
one `/` between two paths. An empty path or one that ends with `/` gets none, and
a path that starts with `/` drops those before it. `normpath` gives the shortest
form of a path. `splitroot` gives an empty text, the root and the rest, and
`split_extension` the path without its extension and the extension. `expandvars`
and `expanduser` put in the values of variables and the home directory.
`split_extension` and `expanduser` are declared to raise.
:::

:::readable MojoGrimoire.Parse.bindJoinPath
*Definition: joining several texts.* `p.joinpath(a, b)` is
`p.joinpath(a).joinpath(b)`. With no text it is a copy of the path.
:::

:::readable MojoGrimoire.Parse.textForm MojoGrimoire.Parse.withTextForm
*Definition: texts for paths.* A function on paths has a second form that takes a
`String` as it is. So what holds the text lives until the call ends: in
`exists(f.name)` the file handle `f` is still there.
:::

:::readable MojoGrimoire.Parse.descriptorSource MojoGrimoire.Parse.descriptorBytesSource MojoGrimoire.Parse.descriptorSources MojoGrimoire.Parse.bindOutput MojoGrimoire.Parse.bindOutputsIn MojoGrimoire.Parse.bindOutputs
*Rule: `stdout`, `stderr` and `stdin`.* Each is a value of a type that no program can
name, and can be copied. `print(a, file=stderr)` prints to it. `write` and
`write_bytes` need a variable that holds a copy, since the names themselves cannot
change: an assignment to one is an `immutablePlace`. The type conforms to `Writer`, so
a function that takes any writer can take that variable. A variable of the program with one of these
names hides it from its declaration to the end of the block. What is
written to `stderr` is no part of what the program prints. `stdin` has the same type, and
nothing that reads: a program reads its input with `input`.
:::

```pins
MojoGrimoire.Parse.osSources 8890001274033040220

MojoGrimoire.Parse.osPathSources 786157903339322022

MojoGrimoire.Parse.bindJoin 8336907560417884346

MojoGrimoire.Parse.descriptorSource 5001119874052259414

MojoGrimoire.Parse.descriptorSources 14557614877114556737

MojoGrimoire.Parse.bindOutput 11900506167583899480

MojoGrimoire.Parse.bindJoinPath 6944754864678327591

MojoGrimoire.Parse.textForm 11243027221244560321

MojoGrimoire.Parse.withTextForm 8949549760743408361

MojoGrimoire.Parse.descriptorBytesSource 14420998089868571161

MojoGrimoire.Parse.bindOutputsIn 7195914260112286822

MojoGrimoire.Parse.bindOutputs 14399439672232089283
```
