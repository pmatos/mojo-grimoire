import VersoManual
import MojoGrimoire.Soundness.Destructor
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running destructors" =>

:::moduleDocs
:::

Destroying a struct that declares `__deinit__` moves the value into a new cell, which `self` names, and runs the body of the destructor. That body may print, make new values, call functions, and change or destroy the fields of `self`. The results here assume that every destructor is safe: run from a complete value, its body changes nothing outside the cell of `self`. Under that assumption, destroying a value changes no part of the store that was there before.

:::readable MojoGrimoire.Soundness.Wholes MojoGrimoire.Soundness.Wholes.each
*Definition: complete values.* A relation between types and values is one of complete values when such a value can be read, one of a struct type is a struct that has the declared fields in order, each a complete value of its declared type, and each element of a complete list is a complete value. In particular each field of a complete struct value is a complete value of some type.
:::

:::readable MojoGrimoire.Soundness.selfEnv MojoGrimoire.Soundness.SafeDestructors MojoGrimoire.Soundness.SafeDestructors.mono MojoGrimoire.Soundness.SafeDestructors.none
*Definition: safe destructors.* A destructor starts with one variable, `self`, which it does not own as a whole. Every destructor of a program is safe below some fuel when, at each smaller fuel and from any store in which the cell of `self` holds a complete value of the struct, its body runs safely and spares every part outside that cell. Safety below some fuel gives safety below any smaller fuel, and a program with no `__deinit__` has only safe destructors.
:::

:::readable MojoGrimoire.Soundness.Spares.afterFresh
When a store spares the whole of an earlier one, and a further change spares everything outside places in cells allocated since the earlier store, the store after the change spares the whole earlier store.
:::

:::readable MojoGrimoire.Soundness.Spares.fresh MojoGrimoire.Soundness.destroyValues
A change that spares everything outside a cell just allocated spares the whole store from before. Destroying values in order spares the whole store when destroying each of them does.
:::

:::readable MojoGrimoire.Soundness.destroyComplete
*Theorem: complete values can be destroyed.* When every destructor is safe below some fuel, a complete value can be destroyed with that fuel: its destructor runs, or its fields or elements are destroyed in order, and the whole store is spared.
:::

:::readable MojoGrimoire.Soundness.WholeFields.layout MojoGrimoire.Soundness.WholeValue.wholes
The fields of a whole struct value have the declared names, in order, and each is whole at its declared type. Whole values are therefore complete values.
:::

:::readable MojoGrimoire.Soundness.WholeValue.destroys MojoGrimoire.Soundness.WholeValue.destroyRef MojoGrimoire.Soundness.WholeValue.destroyTemporary
*Theorem: whole values can be destroyed.* When every destructor is safe with less fuel, a whole value can be destroyed, and destroying the one at a place clears that place and spares every part of the store apart from it. When that place is in a cell allocated after some earlier store, such as the cell of a temporary of a call, and the store before the destruction spares the whole earlier store, so does the store after it, whatever cells the destructors allocate.
:::

:::readable MojoGrimoire.Soundness.selfField_located MojoGrimoire.Soundness.lookup_declared MojoGrimoire.Soundness.Wholes.field
The place `self.f` in a destructor names the field `f` of the cell of `self`. A field of a complete struct value is a complete value of its declared type.
:::

:::readable MojoGrimoire.Soundness.destructorEntry
When the cell of `self` holds a complete value and every destructor is safe with less fuel, a block that starts by destroying distinct declared fields of `self`, each conditionally or not, clears each of these fields, and runs the rest of the block with every other part as it was.
:::

```pins
MojoGrimoire.Soundness.Wholes 13189310091277589497

MojoGrimoire.Soundness.Wholes.each 13543885968547717024

MojoGrimoire.Soundness.selfEnv 7574759970758936020

MojoGrimoire.Soundness.SafeDestructors 231284966880107894

MojoGrimoire.Soundness.SafeDestructors.mono 10925331591846511827

MojoGrimoire.Soundness.SafeDestructors.none 1458630440791904289

MojoGrimoire.Soundness.Spares.afterFresh 6153713119040752159

MojoGrimoire.Soundness.Spares.fresh 10523087543710761646

MojoGrimoire.Soundness.destroyValues 4661896753469042205

MojoGrimoire.Soundness.destroyComplete 11833246346211407791

MojoGrimoire.Soundness.WholeFields.layout 12107817332111583439

MojoGrimoire.Soundness.WholeValue.wholes 10631886263603612340

MojoGrimoire.Soundness.WholeValue.destroys 326033405562090881

MojoGrimoire.Soundness.WholeValue.destroyRef 6521347888216400457

MojoGrimoire.Soundness.WholeValue.destroyTemporary 14273778681122969648

MojoGrimoire.Soundness.selfField_located 14404253270554016460

MojoGrimoire.Soundness.lookup_declared 11042663344720606106

MojoGrimoire.Soundness.Wholes.field 9830929619497389948

MojoGrimoire.Soundness.destructorEntry 15736026776721445536
```
