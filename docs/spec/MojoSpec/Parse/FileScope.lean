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

Which syntax error of a file is reported first. Those of the lines at file
scope come before the errors within declarations.

:::readable MojoGrimoire.Parse.bareLine MojoGrimoire.Parse.nameError MojoGrimoire.Parse.partEnd MojoGrimoire.Parse.importLineError MojoGrimoire.Parse.constantError
*Definition: a line that declares.* The name of a `def`, a `struct`, a `trait`
or a constant stands on the line of that word, and is neither `_` nor a
keyword. A constant has a `:`, a `=`, a `,` or a `[` after its name. An
`import`, a `from` and a line of `pass`, `break`, `continue` and `...` end at
the end of their line or at a `;`. They open no block, so a deeper line after
one is an error.
:::

:::readable MojoGrimoire.Parse.refusedKeywords MojoGrimoire.Parse.statementError MojoGrimoire.Parse.fileLineError
*Definition: errors at file scope.* A line is at file scope when it starts a
statement outside every block. These lines are errors there:

: a line that should declare something

  one that breaks the rules above;

: a statement

  an expression, a string literal, `var`, `alias`, `return`, `class`, a
  compound statement, a `comptime if`, `for`, `while` or `assert`, and `async`
  before anything but `def`. When the statement is itself a syntax error, that
  error is the one reported;

: a line after a decorator

  when it is no declaration, and no other decorator.

A declaration starts its line: a `def`, `struct` or `trait` after a `;` is an
error. A line that starts with `fn`, `__extension`, `__enum` or a decorator is
no error at file scope.
:::

:::readable MojoGrimoire.Parse.LineWalk MojoGrimoire.Parse.walkLines MojoGrimoire.Parse.afterModuleDocstring MojoGrimoire.Parse.fileScopeError
*Definition: the first error at file scope.* The lines outside every block, and
the parts of one between `;`, are taken in the order of the file. The first
that is an error gives the error of the file scope. An error at file scope is
reported before every error of a declaration's signature, of a struct's member
or of a body, even one earlier in the file.

A string literal alone on the first line of a file is the docstring of the
file, and one alone on the line after a constant is that of the constant. A
line that starts with `;` is an error, except after such a docstring.
:::

:::readable MojoGrimoire.Parse.memberLineError MojoGrimoire.Parse.checkMembers
*Definition: errors of members.* The members of a type are read in the same way
before any of their types and bodies. A member is a `def` on a line of its own,
a field, a constant, a decorator, or `pass` or `...`. Any other line is an
error, and so is a member whose name is missing or is a keyword. A method may
have a keyword as its name.
:::

:::readable MojoGrimoire.Parse.firstFileError
*Rule: the first error of a file.* A string with no closing quote and an
unexpected character are errors of the file too. The earlier of such an error
and the first error at file scope is reported, the former when both are on one
line. It comes before every other syntax error.
:::

```pins
MojoGrimoire.Parse.bareLine 6167949144787141093

MojoGrimoire.Parse.nameError 17077890906158184927

MojoGrimoire.Parse.fileLineError 2072287562252760595

MojoGrimoire.Parse.fileScopeError 1876619016853678309

MojoGrimoire.Parse.firstFileError 9210953894324252574
```
