import VersoManual
import MojoGrimoire.Parse.FileScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.FileScope` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Errors at file scope: readable blocks" =>

:::moduleDocs
:::

Which syntax error of a file is reported first. A line at file scope that
declares nothing comes before the errors within declarations.

:::readable MojoGrimoire.Parse.bareLine MojoGrimoire.Parse.nameError MojoGrimoire.Parse.fileLineError MojoGrimoire.Parse.fileScopeError MojoGrimoire.Parse.fileScopeError.go
*Definition: errors at file scope.* A line is at file scope when it starts
a logical line outside every block. An error at file scope is reported
before every error of a declaration's signature, of a struct's member or of
a body, even one earlier in the file. The first error at file scope in the
order of the file is reported.

These lines are errors at file scope:

: an indented first line

  and a `;` that starts a line at column zero;

: a declaration with no bindable name

  a `def`, `struct` or `trait` whose name is missing, `_` or a keyword
  (`nameError`);

: a statement

  an expression, a string literal, `var`, `alias`, `return`, `class`, a
  compound statement, a `comptime if`, `for`, `while` or `assert`, and
  `async` before anything but `def`.

A line that starts with `fn`, `from`, `import`, `__extension`, `__enum` or
a decorator is no error at file scope. Neither is any other `comptime`, nor
a line of `pass`, `break`, `continue` and `...` alone (`bareLine`). A string
literal alone on the first line of a file is the module's docstring.
:::

```pins
MojoGrimoire.Parse.bareLine 16184940951683492235

MojoGrimoire.Parse.nameError 1343319314356966093

MojoGrimoire.Parse.fileLineError 15326907071919221332

MojoGrimoire.Parse.fileScopeError 10577569966917709602

MojoGrimoire.Parse.fileScopeError.go 10449844890209125119
```
