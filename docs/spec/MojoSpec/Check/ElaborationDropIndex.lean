import VersoManual
import MojoGrimoire.Check.ElaborationDropIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A subscript of a wrapped place" =>

:::moduleDocs
:::

Once its index is evaluated, a subscript checks that no change since the place was located invalidates it, and records a change of an array that it may change. The places a reference may be, their shapes and the references a change invalidates read only the declared types, access modes and origins of the bindings and the place with its releases erased, so the subscript of a place and of a wrapping of it record the same change in two quiet states of the same shape.

:::readable MojoGrimoire.Check.TypeCleanup.strip_rebase MojoGrimoire.Check.TypeCleanup.through_strip MojoGrimoire.Check.TypeCleanup.shape_wraps MojoGrimoire.Check.TypeCleanup.resolve_wraps
Erasing commutes with putting a place in the stead of a root, and keeps whether a place goes through a transfer and its shape. The places that a place and a wrapping of it may be, in two states of the same shape, are the same once erased.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_mutable
Whether a subscript may change the place it reads is the same at a place and at a wrapping of it, in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Paired MojoGrimoire.Check.TypeCleanup.Paired.same MojoGrimoire.Check.TypeCleanup.paired_map
*Definition: paired lists.* Two lists are paired by a relation when they have the same length and their elements are related position by position. A list is paired with itself by equality, and two lists with the same image are paired by having the same image.
:::

:::readable MojoGrimoire.Check.TypeCleanup.loop_reads MojoGrimoire.Check.TypeCleanup.loop_reads_bind MojoGrimoire.Check.TypeCleanup.loop_reads_same MojoGrimoire.Check.TypeCleanup.loop_same MojoGrimoire.Check.TypeCleanup.loop_same_bind
A loop over paired lists gives the same value in two states when its body does at each pair and changes neither state, or keeps the two states of the same shape when its body does, the second keeping its frame; and so does the loop followed by the same continuation.
:::

:::readable MojoGrimoire.Check.TypeCleanup.shape_lowered MojoGrimoire.Check.TypeCleanup.invalidated_lowered
The shape of a place and of a wrapping of it, and the references that a change invalidates, are the same in two states of the same shape, and computing them changes neither state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.unchanged_lowered
The check that no change since a place was located invalidates it succeeds at a wrapping of the place in a quiet state of the same shape when it succeeds at the place, and changes neither state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Same.modify MojoGrimoire.Check.TypeCleanup.record_lowered
Changing the same fields other than the bindings keeps two states of the same shape so, and recording a change of a place and of a wrapping of it does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_subscript
A subscript of a wrapping of a place, once its index is evaluated, follows the subscript of the place in two quiet states of the same shape.
:::

```pins
MojoGrimoire.Check.TypeCleanup.strip_rebase 6367944705419836948

MojoGrimoire.Check.TypeCleanup.through_strip 7242137622259520660

MojoGrimoire.Check.TypeCleanup.shape_wraps 7308530991044198777

MojoGrimoire.Check.TypeCleanup.resolve_wraps 11436744514357363208

MojoGrimoire.Check.TypeCleanup.follows_mutable 10742252647339456664

MojoGrimoire.Check.TypeCleanup.Paired 15356754475830546715

MojoGrimoire.Check.TypeCleanup.Paired.same 14351005415426006543

MojoGrimoire.Check.TypeCleanup.paired_map 7341108663853714022

MojoGrimoire.Check.TypeCleanup.loop_reads 17565214858786605733

MojoGrimoire.Check.TypeCleanup.loop_reads_bind 11597501688939143842

MojoGrimoire.Check.TypeCleanup.loop_reads_same 8133156338675311142

MojoGrimoire.Check.TypeCleanup.loop_same 9232974149329227667

MojoGrimoire.Check.TypeCleanup.loop_same_bind 5893896917075870524

MojoGrimoire.Check.TypeCleanup.shape_lowered 14392091819478318938

MojoGrimoire.Check.TypeCleanup.invalidated_lowered 8611942666685898202

MojoGrimoire.Check.TypeCleanup.unchanged_lowered 9109046958821981471

MojoGrimoire.Check.TypeCleanup.Same.modify 16576980390342063417

MojoGrimoire.Check.TypeCleanup.record_lowered 13163016669610367424

MojoGrimoire.Check.TypeCleanup.follows_subscript 11542861806003430742
```
