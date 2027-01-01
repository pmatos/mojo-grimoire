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
of some file, to a module, to a name of the prelude, to a name of the
library that the prelude lacks, or to one that this specification does not
cover. A module comes with the modules inside it
that an `import` made reachable through this name.
:::

:::readable MojoGrimoire.Parse.LinkErrorKind MojoGrimoire.Parse.LinkError MojoGrimoire.Parse.Stop MojoGrimoire.Parse.Stop.toError MojoGrimoire.Parse.linkFail
*Definition: errors of imports.* A module or a name that is not found, a name
that two imports give to different things, and an import where none may stand
are errors of the class `invalidImport`. A name declared twice is a
`duplicate`. An extension of what is no struct has an unknown name, and what is wrong in its list of traits is a `traitConformance` or a `valueAsType`. A `from` import that leads back to itself is a `recursive`
reference. A `raise` outside every function is a `raisingCall`, and the
argument of an import's `@stable` can be an `invalidDecorator`. The name of a module is a value of a type of its own, which has no
operation, so what a program does with it is no error of imports.
Each error has the file and the line where it stands. It is a cycle, and no
error yet, while the lookup may still find another meaning (`Stop`).
:::

:::readable MojoGrimoire.Parse.ReadModule MojoGrimoire.Parse.LinkState MojoGrimoire.Parse.Link
Each file is read at most once. The files are numbered in the order in which
they are first read, the main file with 0. What a `from` import leads to is
looked up at most once, too.
:::

:::readable MojoGrimoire.Parse.extensionNumber MojoGrimoire.Parse.ReadModule.extensions MojoGrimoire.Parse.LinkState.starred MojoGrimoire.Parse.LinkState.sees MojoGrimoire.Parse.LinkState.adding
*Rule: the extensions that a file sees.* A file sees its own extensions first. Then come those of the files that it
imports with `*`, the last such import first and each file followed by its own star imports. Then come those that `from`
imports added, in the order in which their names were resolved. Resolving a name of `from a import n` adds all that
`a` sees at that moment, whatever `n` is. What `a` gets to see later is not added.
:::

:::readable MojoGrimoire.Parse.inPrelude MojoGrimoire.Parse.libraryEntity MojoGrimoire.Parse.lacksName MojoGrimoire.Parse.mayBeUnlisted
*Rule: names of a module of the library.* `std.prelude` has every name of the
prelude, `List` included. Any other package has the names listed for it and the
modules inside it, and a name that it lacks is an error, as is one that a module in a file of
its own lacks. A private name has no meaning here, nor has one for Python or another device. The names that `std.complex`
declares anew, such as its `abs`, have no meaning here.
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
and an error at file scope. An `invalidDecorator` comes before all of them. Then the files of its star imports are read, the
last one first. What is wrong with a `from` import is found only when its
name is needed.
:::

:::readable MojoGrimoire.Parse.Imported MojoGrimoire.Parse.Imported.entity MojoGrimoire.Parse.Imported.add
*Rule: one name from several imports.* A second `from` import may give a name
only the declaration that it has already. Otherwise the name is ambiguous, an
error at the second import, used or not.

A module found inside a package (`from p import m`, where the file of `p` has
no `m`) is an exception: as the second one it is never an error. The name then
means this module, and no longer the function, type or constant that the first
import gave it. It keeps its meaning if that is another module so found, or a
struct of the file. The order matters: after `from p import m as f`, the line
`from a import g as f` is an error.
:::

:::readable MojoGrimoire.Parse.linkFuel MojoGrimoire.Parse.lookupName MojoGrimoire.Parse.lookupName.member
*Rule: the lookup of a name in a file.* The first of these that has the name
gives its meaning:

1. the declarations of the file, and its imports of the name;
2. its star imports, the last one first;
3. the prelude, and `std` for the package `std`, of which it reaches no module.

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
MojoGrimoire.Parse.linkFuel 3141222192107218326

MojoGrimoire.Parse.Entity 759021075290926928

MojoGrimoire.Parse.LinkErrorKind 10909116598085083838

MojoGrimoire.Parse.LinkError 5961322583471633106

MojoGrimoire.Parse.Stop 14969693049585220249

MojoGrimoire.Parse.Stop.toError 12302424259365411909

MojoGrimoire.Parse.linkFail 12823209259407324597

MojoGrimoire.Parse.ReadModule 13931004010387906754

MojoGrimoire.Parse.LinkState 12021603268816504623

MojoGrimoire.Parse.Link 4550637128121864289

MojoGrimoire.Parse.libraryEntity 13755903611308837643

MojoGrimoire.Parse.Binder 6900596100615135427

MojoGrimoire.Parse.Binder.mayRepeat 3668853800168496836

MojoGrimoire.Parse.Item.binds 10788154356825952781

MojoGrimoire.Parse.locate 12046492098779920113

MojoGrimoire.Parse.readModule 1543877560796088297

MojoGrimoire.Parse.checkItems 18153009951305172538

MojoGrimoire.Parse.lookupName 16497189084670872313

MojoGrimoire.Parse.lookupName.member 6263456352842330690

MojoGrimoire.Parse.inPrelude 9951891132746803521

MojoGrimoire.Parse.lacksName 5090553278652538291

MojoGrimoire.Parse.Imported 12301157864108362490

MojoGrimoire.Parse.Imported.entity 7050243840430767979

MojoGrimoire.Parse.Imported.add 16713922001346071441

MojoGrimoire.Parse.mayBeUnlisted 10545565533172232935

MojoGrimoire.Parse.extensionNumber 2219656189730756714

MojoGrimoire.Parse.ReadModule.extensions 6503619518340146271

MojoGrimoire.Parse.LinkState.starred 6751274503184896155

MojoGrimoire.Parse.LinkState.sees 15116202900464878388

MojoGrimoire.Parse.LinkState.adding 2434409981055989949

```
