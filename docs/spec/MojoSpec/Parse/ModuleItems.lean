import VersoManual
import MojoGrimoire.Parse.ModuleItems
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The declarations of a file" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ItemKind MojoGrimoire.Parse.ItemForm MojoGrimoire.Parse.Item
*Definition: items.* An item of a file is an import, the declaration of a
name at file scope, or an extension of a struct. The declarations are those of a function, a struct,
a trait or a constant, with its decorators and its block. An extension declares no name of the file.
:::

:::readable MojoGrimoire.Parse.fileScopePieces MojoGrimoire.Parse.joinDecorators MojoGrimoire.Parse.afterDecorators MojoGrimoire.Parse.itemsOf
Each logical line at file scope starts an item, and the lines indented under
it belong to it. A decorator belongs to the declaration after it. Imports may
share a line, with `;` between them. A line that declares nothing, such as
the docstring of the file, is no item.
:::

:::readable MojoGrimoire.Parse.Item.extensionMembers
The members of an extension are its methods and its constants. What a function in it declares is none.
:::

:::readable MojoGrimoire.Parse.FileItems MojoGrimoire.Parse.fileItems
*Rule: errors in an imported file.* An error at file scope is an error of
the file, and is reported when the file is read, after what is wrong with the
items before it. An error inside a declaration, even one of syntax, is
reported only when the program needs that declaration.
:::

```pins

MojoGrimoire.Parse.ItemKind 12044176221870227789

MojoGrimoire.Parse.ItemForm 7495455400002719074

MojoGrimoire.Parse.Item 7152269635537468108

MojoGrimoire.Parse.fileScopePieces 7026171248256816831

MojoGrimoire.Parse.joinDecorators 10493617752523576168

MojoGrimoire.Parse.afterDecorators 675867765856382154

MojoGrimoire.Parse.itemsOf 2938933567358935138

MojoGrimoire.Parse.FileItems 9679352612869875403

MojoGrimoire.Parse.fileItems 9659607450333418521

MojoGrimoire.Parse.Item.extensionMembers 12469671770690138270

```
