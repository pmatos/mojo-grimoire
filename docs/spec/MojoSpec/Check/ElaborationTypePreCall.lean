import VersoManual
import MojoGrimoire.Check.ElaborationTypePreCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destructions before a call" =>

:::moduleDocs (fingerprint := "3430623829774859751")
:::

:::readable MojoGrimoire.Check.TypeCleanup.Readable MojoGrimoire.Check.TypeCleanup.Readable.extends MojoGrimoire.Check.TypeCleanup.readable_reads MojoGrimoire.Check.TypeCleanup.resolve_same (fingerprint := "16292488448955827841")
A place is readable when it is typed, its variable is visible and so are the origins of a reference variable. Readability survives any change that keeps the visible declarations. A readable place reads, in a quiet state, without changing anything. The places that a reference may point into are the same in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Borrows MojoGrimoire.Check.TypeCleanup.Borrows.same MojoGrimoire.Check.TypeCleanup.apart_none (fingerprint := "16844297871809103764")
An argument is borrowed safely across a set of replaced places when it is readable and none of its possible places overlaps a replaced one. A named place gives its possible places, a temporary cell gives none, and any other argument gives them in every state of the same shape. Safe borrowing survives any change of the same shape. A list of places that overlaps no replaced one has no overlapping member.
:::

:::readable MojoGrimoire.Check.TypeCleanup.captured_loop MojoGrimoire.Check.TypeCleanup.borrow_read MojoGrimoire.Check.TypeCleanup.ok_bind MojoGrimoire.Check.TypeCleanup.quiet_borrows (fingerprint := "7486977519407089335")
In a quiet state, every argument borrowed at the callee's entry that is borrowed safely is read again without changing anything, and overlaps no replaced place. The check of the borrowed arguments then succeeds and keeps the state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Replaced MojoGrimoire.Check.TypeCleanup.replaced_same MojoGrimoire.Check.TypeCleanup.pre_borrows MojoGrimoire.Check.TypeCleanup.Same.aimed (fingerprint := "11991782489564711217")
The places replaced before a call are those that the assigned reference may point into, when the destructions before the call include the target and the target's variable is a reference; otherwise there are none. They are the same in two states of the same shape. Finding them changes nothing, so the borrowed arguments are checked against them in the state that the destructions leave.
:::

:::readable MojoGrimoire.Check.TypeCleanup.pre_call MojoGrimoire.Check.TypeCleanup.pre_method (fingerprint := "12406845496119945686")
In a quiet state outside instantiation, the destructions before a free call or a method call succeed and keep the shape of the state. They may include the in-place destruction of the old target of an assignment through a local reference, whose variable is visible. Every argument the callee borrows at entry must be borrowed safely across the replaced places. A method's receiver is typed, and it is borrowed through `self` like any other argument.
:::

:::readable MojoGrimoire.Check.TypeCleanup.wrapped_call (fingerprint := "14113702945051802149")
An expression other than a binary operation, such as a call or method call, with destructions once its operands are read, once it is done and after the temporaries it borrows end, has the type of the same expression without them, and keeps the shape of the state. This holds when the destructions due before it is performed succeed and keep the shape, and the later ones are of destructible places.
:::
