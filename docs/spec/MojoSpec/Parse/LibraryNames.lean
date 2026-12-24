import VersoManual
import MojoGrimoire.Parse.LibraryNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.packageModules MojoGrimoire.Parse.packageNames MojoGrimoire.Parse.packageOwn MojoGrimoire.Parse.packageRow
*Definition: the packages of the library.* Each package has the modules inside
it and the names of its own file, such as `sqrt` in `std.math`. A program that
imports a name of these that this specification does not describe is outside
the subset only where it uses the name. Where a package has a name that every
file has, such as `List` in `std.collections`, the two are one declaration,
but for the few that the package declares itself.
:::

:::readable MojoGrimoire.Parse.isLibraryModule MojoGrimoire.Parse.libraryHas
*Rule: what the library lacks.* An import of a module that the library does
not have is an error, and so is a name that a package does not have. A module
that is no package, such as `std.math.math`, has names that are not listed
here, so a program that takes one from it is outside the subset.
:::

```pins

MojoGrimoire.Parse.packageModules 10234180498763351528

MojoGrimoire.Parse.packageNames 15830586138054809367

MojoGrimoire.Parse.packageOwn 15672577955716960760

MojoGrimoire.Parse.packageRow 10179418567799341194

MojoGrimoire.Parse.isLibraryModule 15882216592836046178

MojoGrimoire.Parse.libraryHas 7149930917114499253
```
