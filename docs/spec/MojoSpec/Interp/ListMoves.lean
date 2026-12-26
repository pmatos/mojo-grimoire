import VersoManual
import MojoGrimoire.Interp.ListMoves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Interp.ListMoves` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails when
the Lean changes under it.
-/

#doc (Manual) "The moves inside a list: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.exchangeMoves MojoGrimoire.Interp.positions
*Definition: an exchange.* To exchange the elements at $`i` and $`j`, the
first is moved out, the second is moved to $`i`, and the first is moved to
$`j`. An element is not exchanged with itself. The indices that a method
takes are its arguments that are integers from zero up.
:::

:::readable MojoGrimoire.Interp.roomFor MojoGrimoire.Interp.extendsBySpan
*Definition: the room a method needs.* On a list of $`n` elements,
`append` and `insert` need room for $`n + 1`, `extend` for $`n` and the
elements it adds, whether they come from a list, an array or a view, and
`resize` for the length it is given.
:::

:::readable MojoGrimoire.Interp.movesBefore
*Rule: the moves before the change.* When a method needs more room than the
list has, every element is moved to the new storage, the first first. So
does `reserve` when it asks for more than the list has room for. `insert(i, v)` then moves the elements from the last down to the one at $`i`, each
one place up. `pop(i)` moves the element at $`i` out of its place, then
each one behind it one place down, and then moves the result out of the
method. So the element is moved twice, also when it is the last one.
`reverse()` exchanges the first element and the last, then the second and
the one before the last, up to the middle. `swap_elements(i, j)` makes one
exchange, and so does `unsafe_swap_elements(i, j)` of a view. No other method moves an element.
:::

:::readable MojoGrimoire.Interp.movesInto
*Rule: an element that comes in.* `append(v)`, `insert(i, v)` and
`unsafe_set(i, v)` move $`v` into its place, once the list has room there and
the element it replaces is destroyed. `extend` moves each element of a list
that it consumes, in order. A copy that a method makes is made in place.
:::

:::readable MojoGrimoire.Interp.moveElements MojoGrimoire.Interp.withMoves
*Definition: a method with its moves.* A move of an element runs the move
initializer of its type, or those of its parts. A list that is an element
moves as a whole, with no move of its own elements. `swap_elements` of a view moves
the elements that it exchanges in the same order. When no type of the
program declares a move initializer, no move can be seen.
:::

```pins
MojoGrimoire.Interp.exchangeMoves 10864277129192399553

MojoGrimoire.Interp.positions 15739191729552435518

MojoGrimoire.Interp.roomFor 17083758197172985894

MojoGrimoire.Interp.extendsBySpan 6406780803770972156

MojoGrimoire.Interp.movesBefore 11686872631705313703

MojoGrimoire.Interp.movesInto 13281095454993011575

MojoGrimoire.Interp.moveElements 12682058381595175535

MojoGrimoire.Interp.withMoves 1502578343854860975
```
