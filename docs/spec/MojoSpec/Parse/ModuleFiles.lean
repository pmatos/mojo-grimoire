import VersoManual
import MojoGrimoire.Parse.ModuleFiles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The files of a program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.FileNode MojoGrimoire.Parse.ModuleFiles MojoGrimoire.Parse.initPart MojoGrimoire.Parse.FoundModule MojoGrimoire.Parse.ModuleFiles.text MojoGrimoire.Parse.ModuleFiles.isDirectory
*Definition: the files of a program.* Below the root of a program stand files
and directories (`FileNode`), each at a path of names. A program is what
stands there and the path of its main file (`ModuleFiles`). A directory is a
package. Its own declarations are those of its file `__init__.mojo`, and a
directory without that file declares nothing.
:::

:::readable MojoGrimoire.Parse.ModuleFiles.find MojoGrimoire.Parse.modulePathOf
*Rule: the module at a path.* The module at a path is the first of these that
exists: the directory with an `__init__.mojo`, the file, the directory
without one. The others are never looked at. With `a.mojo` beside a directory
`a` that has no `__init__.mojo`, the module `a.b` does not exist, whatever the
directory holds.
:::

:::readable MojoGrimoire.Parse.relativeBase
*Rule: relative names.* A name without dots starts from the root, in every
file. One dot stands for the package that holds the file, and each further
dot for the package around it. It is an error when there is no such package.
The main file has none, even inside a package, so it cannot use dots.
:::

:::readable MojoGrimoire.Parse.showPath MojoGrimoire.Parse.showFile
A module is written with dots between its names, as `p.m`, and a file with
slashes and its ending, as `p/m.mojo`.
:::

```pins

MojoGrimoire.Parse.FileNode 2154539417761004429

MojoGrimoire.Parse.ModuleFiles 6064003971338170851

MojoGrimoire.Parse.initPart 6028806533563456725

MojoGrimoire.Parse.FoundModule 17993612564124223176

MojoGrimoire.Parse.ModuleFiles.text 8595696678138470400

MojoGrimoire.Parse.ModuleFiles.isDirectory 9517873067720237961

MojoGrimoire.Parse.ModuleFiles.find 14827406107359198827

MojoGrimoire.Parse.modulePathOf 8592761777806865926

MojoGrimoire.Parse.relativeBase 15053387952876251453

MojoGrimoire.Parse.showPath 16199648306681035475

MojoGrimoire.Parse.showFile 9717511014737964697
```
