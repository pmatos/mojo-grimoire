import VersoManual
import MojoGrimoire.Core.Names
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Names`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Names: readable blocks" =>

:::moduleDocs
:::

The names of the core calculus: those that a program writes, and those that this
specification makes from them for the declarations of an overloaded name.

:::readable MojoGrimoire.Core.Name MojoGrimoire.Core.Name.hidden MojoGrimoire.Core.Name.shown MojoGrimoire.Core.Name.libraryMark MojoGrimoire.Core.Name.ofLibrary
*Definition: names.* A name $`x` is a string. Variables, fields, functions,
methods and structs are all named by names, and the context says which. In a name
that a program writes in backticks, an ASCII character that no plain name can have, such as a space or
`*`, stands as a character of its own, so that it is never taken for a part of a
name that this specification makes up. The text of a value shows it as written.
A type that only the library names, in a declaration of its own, has a name that no program can write: it
begins with a mark that no text has. So a
program may declare another one with the name that the library shows.
:::

:::readable MojoGrimoire.Core.Name.unwritten MojoGrimoire.Core.Name.joined
*Definition: a name that no program needs.* It stands between backticks and holds the character that stands
for a line break. No name goes past the end of its line, so a program has one that is equal to it only if it
writes that character, which is private to this specification. A name made from one between backticks stands between
backticks as a whole, so that it is one name inside the name of a type.
:::

:::readable MojoGrimoire.Core.Name.isStart MojoGrimoire.Core.Name.isContinue MojoGrimoire.Core.Name.isIdentifier MojoGrimoire.Core.Name.scanned_isIdentifier
An identifier token begins with a letter or underscore and continues with letters, digits or underscores. The maximal run of these characters from a valid first character always has this spelling.
:::

:::readable MojoGrimoire.Core.Name.loopExits MojoGrimoire.Core.Name.keywords MojoGrimoire.Core.isFunctionTrait MojoGrimoire.Core.isFunctionTrait_hidden MojoGrimoire.Core.isOpenFunction MojoGrimoire.Core.isThinText MojoGrimoire.Core.isOpenFunction_hidden MojoGrimoire.Core.Name.isQuoted MojoGrimoire.Core.Name.isQuoted_hidden MojoGrimoire.Core.Name.isStructName
A struct declaration requires a non-keyword identifier after `struct`, or any
name between backticks, as in ``struct `my type`:``. A
function type that is not `thin`, such as `def(Int) -> Int`, is the trait of
the values that a call with these arguments takes. So is `def[n: Int](Int) -> Int`, with parameters in brackets. It may stand where the name
of a trait does, as in `def apply[F: def(Int) -> Int](f: F)`. No program
declares it, and its name is its text.
The loop exits `break` and `continue` are keywords. The names `mut`,
`out`, `deinit` and `raises` may each name a struct.
:::

:::readable MojoGrimoire.Core.overloadName MojoGrimoire.Core.baseName MojoGrimoire.Core.overloadIndex MojoGrimoire.Core.noMatchName MojoGrimoire.Core.ambiguousName MojoGrimoire.Core.isNoMatchName MojoGrimoire.Core.isAmbiguousName MojoGrimoire.Core.markedBaseName
*Definition: the names of overloads.* The declarations of an overloaded
name `f` stand under names of their own, in the order of the file: the
first under `f`, and the $`i`-th after it under `f$i`. The name a
declaration was written with drops that index, and a name with no index
is its own. A call of `f` that fits no declaration names `f$?`, and one
that fits two equally well names `f$!`; the name it was written with
drops those two characters. No name written in a program holds `$`.
:::

```pins
MojoGrimoire.Core.Name 1001555193360169021

MojoGrimoire.Core.Name.hidden 17894118361816213594

MojoGrimoire.Core.Name.isContinue 3661293612122695077

MojoGrimoire.Core.Name.isIdentifier 15360539626709646876

MojoGrimoire.Core.Name.isQuoted 7378382971305194921

MojoGrimoire.Core.Name.isQuoted_hidden 7670784071727127666

MojoGrimoire.Core.Name.isStart 2222413559883163121

MojoGrimoire.Core.Name.isStructName 3399294701066458779

MojoGrimoire.Core.Name.keywords 16705694696628628281

MojoGrimoire.Core.Name.loopExits 17269032901325058248

MojoGrimoire.Core.Name.scanned_isIdentifier 14910468100224229618

MojoGrimoire.Core.Name.shown 17334040007328276788

MojoGrimoire.Core.Name.joined 9670750632257791778

MojoGrimoire.Core.Name.unwritten 8322712088025453766

MojoGrimoire.Core.Name.ofLibrary 57204498338937364

MojoGrimoire.Core.Name.libraryMark 7681441502461006302
MojoGrimoire.Core.ambiguousName 18103193993341619931

MojoGrimoire.Core.baseName 12391134362860773503

MojoGrimoire.Core.isAmbiguousName 17137597570764382797

MojoGrimoire.Core.isFunctionTrait 10880191887877660559

MojoGrimoire.Core.isFunctionTrait_hidden 17294979018476109602

MojoGrimoire.Core.isNoMatchName 13470814106124841654

MojoGrimoire.Core.markedBaseName 10227330432262050497

MojoGrimoire.Core.noMatchName 3380364885549218648

MojoGrimoire.Core.overloadIndex 12694516303182708125

MojoGrimoire.Core.overloadName 8839912704566241859

MojoGrimoire.Core.isOpenFunction 10785537796818473996

MojoGrimoire.Core.isThinText 988397214606284077

MojoGrimoire.Core.isOpenFunction_hidden 4099118060036231545
```
