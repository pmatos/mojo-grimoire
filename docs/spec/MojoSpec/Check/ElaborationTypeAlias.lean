import VersoManual
import MojoGrimoire.Check.ElaborationTypeAlias
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "In-place destruction through a reference" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.bindingKey MojoGrimoire.Check.TypeCleanup.Aligned MojoGrimoire.Check.TypeCleanup.Aligned.refl MojoGrimoire.Check.TypeCleanup.Aligned.trans MojoGrimoire.Check.TypeCleanup.Aligned.symm MojoGrimoire.Check.TypeCleanup.Aligned.find
Two lists of bindings are aligned when they hold the same names, declared types and access modes, position by position. Alignment is an equivalence. A name found in one list is found in the other, with the same declared type and access mode.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Same MojoGrimoire.Check.TypeCleanup.Same.fwd MojoGrimoire.Check.TypeCleanup.Same.bwd MojoGrimoire.Check.TypeCleanup.Same.refl MojoGrimoire.Check.TypeCleanup.Same.trans MojoGrimoire.Check.TypeCleanup.Same.silent MojoGrimoire.Check.TypeCleanup.Same.phase
Two states have the same shape when their bindings are aligned and they agree on everything else. Each then keeps every visible declaration of the other. Sameness of shape is reflexive and transitive, and it keeps a quiet state quiet and its phase unchanged.
:::

:::readable MojoGrimoire.Check.TypeCleanup.endStep MojoGrimoire.Check.TypeCleanup.endDrops_loop
A sequence of destructions is a loop over its places that records whether the assignment's target has already ended in place. A reference place may end only as that target, through a mutable reference, and only once. Any other place ends by a strict destruction, which knows the target, so that the element an assignment replaces may end there too.
:::

:::readable MojoGrimoire.Check.TypeCleanup.same_drop MojoGrimoire.Check.TypeCleanup.legal_step MojoGrimoire.Check.TypeCleanup.legal_loop
In a quiet state outside instantiation, a strict or conditional destruction of a destructible place keeps the shape of the state. A strict destruction in the loop keeps the record of the target, and so does any sequence of them.
:::

:::readable MojoGrimoire.Check.TypeCleanup.quiet_read MojoGrimoire.Check.TypeCleanup.rebase_root MojoGrimoire.Check.TypeCleanup.quiet_ends
In a quiet state, a read of a typed place whose variable and reference origins are visible succeeds and changes nothing. Rebasing a place onto an origin keeps the origin's variable. The end checks of the places that a reference may point into each find their variable and change nothing.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Replaceable MojoGrimoire.Check.TypeCleanup.Replaceable.extends MojoGrimoire.Check.TypeCleanup.alias_step
An assignment target is replaceable when its variable is a visible mutable local reference, the target is typed, and every origin of the reference is visible. A replaceable target stays replaceable in any state that keeps the visible declarations. In a quiet state outside instantiation, its first destruction through the reference reads the target, finds its possible places, ends the old value, records the replacement and leaves the state unchanged.
:::

:::readable MojoGrimoire.Check.TypeCleanup.legal_prefix MojoGrimoire.Check.TypeCleanup.Schedule MojoGrimoire.Check.TypeCleanup.end_target
A schedule at an expression boundary is a sequence of destructible places, or such a sequence with the replaceable target at one position. In a quiet state outside instantiation, every such schedule succeeds, gives back the expression's type, and keeps the shape of the state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Kept MojoGrimoire.Check.TypeCleanup.drop_map MojoGrimoire.Check.TypeCleanup.drop_block
Two states agree up to the current statement when their bindings are aligned and they differ at most in the changes that the current statement records. In a quiet state outside instantiation, a block of strict and conditional destruction statements of destructible places succeeds and keeps the state up to the current statement.
:::

```pins
MojoGrimoire.Check.TypeCleanup.bindingKey 8903763209610794441

MojoGrimoire.Check.TypeCleanup.Aligned 6704808550265838504

MojoGrimoire.Check.TypeCleanup.Aligned.refl 15896166218947733996

MojoGrimoire.Check.TypeCleanup.Aligned.trans 16922801698064766447

MojoGrimoire.Check.TypeCleanup.Aligned.symm 12477020934532294866

MojoGrimoire.Check.TypeCleanup.Aligned.find 1708201417798098939

MojoGrimoire.Check.TypeCleanup.Same 11231245323118795790

MojoGrimoire.Check.TypeCleanup.Same.fwd 14772634105665582181

MojoGrimoire.Check.TypeCleanup.Same.bwd 6546131998995844475

MojoGrimoire.Check.TypeCleanup.Same.refl 12742649070420863850

MojoGrimoire.Check.TypeCleanup.Same.trans 5532754883520285095

MojoGrimoire.Check.TypeCleanup.Same.silent 18318749085189598118

MojoGrimoire.Check.TypeCleanup.Same.phase 9262855143061256213

MojoGrimoire.Check.TypeCleanup.endStep 17017344839493070590

MojoGrimoire.Check.TypeCleanup.endDrops_loop 14066997362710094076

MojoGrimoire.Check.TypeCleanup.same_drop 11854495660788381446

MojoGrimoire.Check.TypeCleanup.legal_step 14554845160137673638

MojoGrimoire.Check.TypeCleanup.legal_loop 8271987917826855219

MojoGrimoire.Check.TypeCleanup.quiet_read 14337864983796074031

MojoGrimoire.Check.TypeCleanup.rebase_root 16614718358764337759

MojoGrimoire.Check.TypeCleanup.quiet_ends 8267051743373369092

MojoGrimoire.Check.TypeCleanup.Replaceable 10744262652402109836

MojoGrimoire.Check.TypeCleanup.Replaceable.extends 13644697033767409433

MojoGrimoire.Check.TypeCleanup.alias_step 3345171147523082171

MojoGrimoire.Check.TypeCleanup.legal_prefix 5359264759352942094

MojoGrimoire.Check.TypeCleanup.Schedule 1465240451332468659

MojoGrimoire.Check.TypeCleanup.end_target 16471649515732572314

MojoGrimoire.Check.TypeCleanup.Kept 4512164633831238419

MojoGrimoire.Check.TypeCleanup.drop_block 9100323398561865829

MojoGrimoire.Check.TypeCleanup.drop_map 7846629034622854321
```
