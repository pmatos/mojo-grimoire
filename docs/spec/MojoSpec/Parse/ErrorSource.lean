import VersoManual
import MojoGrimoire.Parse.ErrorSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The library's types of errors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ioErrorSource
*Rule: `IOError`.* An operation on files that fails raises an `IOError`. The text of one
names the operation, the path and the reason, as in
`open no.txt: No such file or directory (os error 2)`. `repr` shows the same parts one by
one. An `IOError` copies implicitly. A program can name the type, which it imports from
`std.io`, but it can neither make a value of it nor compare two. `e.kind()` is all that it
can ask.

The kind is an `IOErrorKind`, an enum whose cases compare, hash and are written as
`IOErrorKind.not_found`. It follows from the number of the error.

- `not_found` is 2, `permission_denied` 1 or 13, and `already_exists` 17.
- `invalid_input` is 22, and the error of a mode that is none.
- `invalid_data` is the error of bytes that are not UTF-8.
- `uncategorized` is every other. The cases `interrupted`, `would_block` and `timed_out`
  are errors that no operation on a file has here.
:::

:::readable MojoGrimoire.Parse.ioOperations MojoGrimoire.Parse.ioOperation MojoGrimoire.Parse.ioOperationsIn
*Definition: the operations on files.* These are the operations whose error is an
`IOError`: opening, reading and moving in a file, removing one, making, listing and
removing directories, `stat`, links, the change of the working directory, the write of
`write_all`, and copying, closing and entering a descriptor. The library
uses some of them too where it raises a plain `Error` with the same text, as for a
temporary file.
:::

:::readable MojoGrimoire.Parse.emptyErrorSource MojoGrimoire.Parse.emptyErrors MojoGrimoire.Parse.emptyDictName
*Rule: the errors of a missing value.* `d[k]` and `d.pop(k)` of a dictionary raise a
`DictKeyError[K]` when `k` is no key, `d.popitem()` of an empty dictionary raises an
`EmptyDictError`, and `o[]` of an empty `Optional[T]` an `EmptyOptionalError[T]`. Such an
error has no parts. A program makes one with `()`. It copies implicitly, does not compare, and is
written, and shown by `repr`, as its type and `()`, such as `DictKeyError[String]()`.
:::

:::readable MojoGrimoire.Parse.typeModules MojoGrimoire.Parse.moduleType? MojoGrimoire.Parse.hasModule MojoGrimoire.Parse.moduleText MojoGrimoire.Parse.homeOf
*Definition: the names of these types.* This holds for these types, for those of files, paths and outputs, and for the small types of the
library, such as `Level`, `SourceLocation`, `OwnedDLHandle` and `Mutex[Int]`. Two types deep in the name of another, or as the
full name that reflection gives, the type stands with the module that declares it:
`std.collections.dict.DictKeyError[String]`. That of an output has two parameters, which
stand as `{}`. A type that a program declares under one of
these names is another type.
A complex number is `std.complex.complex.ComplexSIMD` with its two parameters.
:::

```pins
MojoGrimoire.Parse.ioErrorSource 7904038895349578770

MojoGrimoire.Parse.ioOperations 69698969135667168

MojoGrimoire.Parse.ioOperation 3041446784020627927

MojoGrimoire.Parse.ioOperationsIn 4078407772923914123

MojoGrimoire.Parse.emptyErrorSource 14415208359706868170

MojoGrimoire.Parse.emptyErrors 16653773205210112802

MojoGrimoire.Parse.emptyDictName 16186825977553367249

MojoGrimoire.Parse.typeModules 9321250370073585193

MojoGrimoire.Parse.moduleType? 6968318382688950903

MojoGrimoire.Parse.hasModule 15327656952048942551

MojoGrimoire.Parse.moduleText 18158067862746718394

MojoGrimoire.Parse.homeOf 9802324453464999161
```
