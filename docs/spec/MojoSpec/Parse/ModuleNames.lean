import VersoManual
import MojoGrimoire.Parse.ModuleNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of a module" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Entity
*Definition: what a name refers to.* A name of a file refers to a declaration
of some file, to a module, to a name of the prelude, or to a name of the
library that the prelude lacks. A module comes with the modules inside it
that an `import` made reachable through this name.
:::

:::readable MojoGrimoire.Parse.LinkErrorKind MojoGrimoire.Parse.LinkError MojoGrimoire.Parse.Stop MojoGrimoire.Parse.Stop.toError MojoGrimoire.Parse.linkFail
*Definition: errors of imports.* A module or a name that is not found, a name
that two imports give to different things, and an import where none may stand
are errors of the class `invalidImport`. A name declared twice is a
`duplicate`. A `from` import that leads back to itself is a `recursive`
reference. A module is no value: it may be neither used as one nor called.
Each error has the file and the line where it stands. It is a cycle, and no
error yet, while the lookup may still find another meaning (`Stop`).
:::

:::readable MojoGrimoire.Parse.ReadModule MojoGrimoire.Parse.LinkState MojoGrimoire.Parse.Link
Each file is read at most once. The files are numbered in the order in which
they are first read, the main file with 0. What a `from` import leads to is
looked up at most once, too.
:::

:::readable MojoGrimoire.Parse.inPrelude MojoGrimoire.Parse.libraryEntity
The modules of the library hold the names of the subset that they declare,
and `std.prelude` every name of the prelude, `List` included.
:::

:::readable MojoGrimoire.Parse.Binder MojoGrimoire.Parse.Binder.mayRepeat MojoGrimoire.Parse.Item.binds
*Rule: a name bound twice.* At file scope a name may be bound once, with four
exceptions. Functions may share a name. `import p.m` and `import p.n` both
bind `p`. Two `from` imports may bind one name if both give the same
declaration. A `from` import may follow a struct of its name under the same
condition. Everything else is a `duplicate`.
:::

:::readable MojoGrimoire.Parse.locate MojoGrimoire.Parse.readModule MojoGrimoire.Parse.checkItems
*Rule: finding a module.* The parts of a name are looked for one after the
other, and each package on the way is read. A part that is not found, or that
lies in a file and not in a package, is an error at the import. So is a file
that imports itself.

*Rule: reading a file.* A file is read when a name is first looked up in it.
`import a` alone does not read `a.mojo`. Reading a file checks its items in
the order of the text: an unknown module in an `import`, a name bound twice,
and an error at file scope. Then the files of its star imports are read, the
last one first. What is wrong with a `from` import is found only when its
name is needed.
:::

:::readable MojoGrimoire.Parse.lookupName MojoGrimoire.Parse.lookupName.member
*Rule: the lookup of a name in a file.* The first of these that has the name
gives its meaning:

1. the declarations of the file, and its imports of the name;
2. its star imports, the last one first;
3. the prelude.

A star import leaves out names that start with `_`. It passes on everything
else that the other file can use, the names of the prelude included. After
`from b import *` and `from a import *`, `print` is therefore the prelude's
even if `b` declares its own. A name that a module of the library has, but this
semantics does not describe, is outside the subset when a star import would
bring it.

`from p import n` takes the name `n` of the package `p`, and if there is
none, the module `n` inside it. Files may import each other. Only a name that
is nothing but an import of itself is an error.
:::

```pins
MojoGrimoire.Parse.Entity 276497082174154348

MojoGrimoire.Parse.LinkErrorKind 17087507392870132245

MojoGrimoire.Parse.LinkError 5961322583471633106

MojoGrimoire.Parse.Stop 14969693049585220249

MojoGrimoire.Parse.Stop.toError 12302424259365411909

MojoGrimoire.Parse.linkFail 12823209259407324597

MojoGrimoire.Parse.ReadModule 13931004010387906754

MojoGrimoire.Parse.LinkState 9931038891878447616

MojoGrimoire.Parse.Link 4550637128121864289

MojoGrimoire.Parse.libraryEntity 18293454943132174271

MojoGrimoire.Parse.Binder 6900596100615135427

MojoGrimoire.Parse.Binder.mayRepeat 3668853800168496836

MojoGrimoire.Parse.Item.binds 12811700516411026977

MojoGrimoire.Parse.locate 5995403078978537036

MojoGrimoire.Parse.readModule 3120183441051028457

MojoGrimoire.Parse.checkItems 7457406971865318173

MojoGrimoire.Parse.lookupName 1541716237417488399

MojoGrimoire.Parse.lookupName.member 6698549901444034936

MojoGrimoire.Parse.inPrelude 9951891132746803521
```
