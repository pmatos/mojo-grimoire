import VersoManual
import MojoGrimoire.Parse.Niches
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Niches` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Optional numbers of files: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sparePatterns MojoGrimoire.Parse.nicheOf?
*Rule: the number of no file.* The number -1 names no file, and an `Optional[RawFileDescriptor]` uses it for `None`.
So such an optional value holds nothing as long as the number is -1, also when the program changes the number after the
value was made. `FileDescriptor` and `BorrowedFileDescriptor` do the same.

An `Optional` of a tuple is empty when one element has a pattern that none of its values has. This is the element with the most such
patterns, and the first of several with as many. A text, a list and a view have more of them than a number of a file, a
pointer or a `FileHandle`. So an `Optional` of the pair of the number -1 and `1` is empty, and one of that number and a `String` is not.
:::

:::readable MojoGrimoire.Parse.isNumbered MojoGrimoire.Parse.heldList
*Definition: asking for the number.* An optional value of this kind holds something when the number is not -1. The list
of what it holds has one element then, and else none.
:::

```pins
MojoGrimoire.Parse.sparePatterns 3238384623934160099

MojoGrimoire.Parse.nicheOf? 12557877178887741398

MojoGrimoire.Parse.isNumbered 9631757309863765025

MojoGrimoire.Parse.heldList 5631512412407935700
```
