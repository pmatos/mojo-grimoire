# Current decisions: syntax errors in programs of several files

This page continues [conformance-parse-rejections.md](conformance-parse-rejections.md)
with the syntax errors of programs that import other files (#1817). As
there, each is pinned by a `#guard` test and is no suite program and no
probe of the sweep, since the runner never matches a model syntax error with
a compiler result.

## Which file has the error

A program reads a file when an import leads to it, and reports the first
syntax error of a file's text or at its file scope as soon as it reads it,
needed or not. An error inside a declaration is reported only when the
program needs the declaration: `lazy_syntax_body` of `tests/sweep/modules`
is accepted. Which file is read first is the rule of
`tests/sweep/modules-order/README.md`.

`tests/parse/files.cases.json` holds the programs. A case has its `files`,
the main one `main.mojo`, in place of `statements`, and its result names the
`file` of the error besides the `line`; the model must give both. They were
recorded with the nightly 1.4.0.dev2026121305 on 2026-12-25. Each guard is
in `FilesSyntax.lean`, in `lean/MojoGrimoireTest/Driver/`, where
`errorIn fs file line` says that the program of the files `fs` has its
syntax error there.

| Program | Compiler's first error | Guard |
|---|---|---|
| A line that starts no declaration, in a file that the program reads | expressions must not appear at file scope; 'if' must be contained in a function; global variables are not supported | `errorIn [("main", star), ("a", "x = 1" :: f)] "a.mojo" 1` |
| The same in the `__init__.mojo` of a package on the way to a module, used or not | expressions must not appear at file scope | `errorIn [("main", …), ("p/__init__", ["x y z"]), ("p/a", f)] "p/__init__.mojo" 1` |
| The same in a file whose star import gives nothing that is used | expressions must not appear at file scope | `errorIn [("main", star), ("a", ["print(n2)"])] "a.mojo" 1` |
| The same in a file that a function imports from, used or not | expressions must not appear at file scope | `errorIn [("main", inside), ("a", "print(1)" :: f)] "a.mojo" 1` |
| The same in the main file, before a module that is looked for only in a star import | expressions must not appear at file scope | `errorIn [("main", ["from nope import *", "print(1)"] ++ …)] "main.mojo" 2` |
| A syntax error in the body of a declaration that the program imports | unexpected token in expression | `errorIn [("main", named), ("a", ["def f():", "    print(1 +)"])] "a.mojo" 2` |
| An unknown character or an open string in a declaration that nothing needs | unexpected character; unterminated string | `errorIn [("main", named), ("a", ["def h():", "    print($)"] ++ f)] "a.mojo" 2` and one more |
| A declaration or an import with no name, in a file that the program reads | expected function name; expected module name; expected construct name to import; invalid comptime declaration | the guard over `["def 4(): pass", …]` |
| An indented first line, then a line left of it | statement indentation must match the rest of the block; adjust to align | `errorIn [("main", named), ("a", ["  def h():", "    print(1)"] ++ f)] "a.mojo" 3`, and in one file |
| `from a import ()`, `from a import f,`, `from a import (*)` | expected construct name to import | the guard over `wrongImports` |
| `from a import * as b`, `from a import *, f` | statements must start at the beginning of a line | the same |
| `import (a, b)`, `import match` | expected module name | the same |
| `import .a` | relative imports must use 'from'; did you mean 'from . import a'? | the same |
| Random programs of several files with an expression at file scope | expressions must not appear at file scope | the rows above |

The first line of a file sets the column of its declarations, so a file
whose lines are all indented by the same blanks is accepted, by the compiler
and by the model.

## A name declared twice before the error

A type, a trait or a constant whose name the file already has is reported
where it stands, and so is one named `std`, so that on a line before the
first error of the text or of file scope it is the first error, `duplicate`
(`dup_bad_vs_dup` in `tests/sweep/modules-order`). A function repeated with
the same signature is found only once the declarations are checked, after
every error of the file's text.
