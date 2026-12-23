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

:::readable MojoGrimoire.Parse.bareLine MojoGrimoire.Parse.indentedNext MojoGrimoire.Parse.nameError MojoGrimoire.Parse.fileLineError MojoGrimoire.Parse.fileScopeError MojoGrimoire.Parse.fileScopeError.go MojoGrimoire.Parse.firstFileError
*Definition: errors at file scope.* A line is at file scope when it starts
a logical line outside every block. An error at file scope is reported
before every error of a declaration's signature, of a struct's member or of
a body, even one earlier in the file. The first error at file scope in the
order of the file is reported.

These lines are errors at file scope:

: an indented first line

  a `;` that starts a line at column zero, and an indented line after a
  `from`, an `import` or a line of `pass`, `break`, `continue` and `...`
  alone, which open no block (`indentedNext`);

: a declaration with no bindable name

  a `def`, `struct`, `trait`, `enum` or `union` whose name is missing, `_` or a keyword
  (`nameError`);

: a statement

  an expression, a string literal, `var`, `alias`, `return`, `class`, a
  compound statement, a `comptime if`, `for`, `while` or `assert`, and
  `async` before anything but `def`.

A line that starts with `fn`, `from`, `import`, `__extension`, `__enum` or
a decorator is no error at file scope. Neither is any other `comptime`, nor
a line of `pass`, `break`, `continue` and `...` alone (`bareLine`), by
itself. A string
literal alone on the first line of a file is the module's docstring, and one
alone on the line after a `comptime` declaration is that of the constant.

A string with no closing quote and an unexpected character are errors of
the file too. The earlier of such an error and the first error at file
scope is reported (`firstFileError`), and it comes before every other
syntax error.
:::

```pins
MojoGrimoire.Parse.bareLine 1721011456112006025

MojoGrimoire.Parse.indentedNext 3027263676565553087

MojoGrimoire.Parse.nameError 1728757889961556809


MojoGrimoire.Parse.fileLineError 13062271141540916669

MojoGrimoire.Parse.fileScopeError 17741026532665321954

MojoGrimoire.Parse.fileScopeError.go 5278932546724883900

MojoGrimoire.Parse.firstFileError 6242480043695171674
```
