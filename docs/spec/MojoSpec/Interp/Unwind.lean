import VersoManual
import MojoGrimoire.Interp.Unwind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading operands when a getter raises" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.searchTemps MojoGrimoire.Interp.defer MojoGrimoire.Interp.dropOnRaise MojoGrimoire.Interp.releasing MojoGrimoire.Interp.loadOrRelease MojoGrimoire.Interp.dropBack MojoGrimoire.Interp.dropArg MojoGrimoire.Interp.releasingBacks MojoGrimoire.Interp.dropPendingArg MojoGrimoire.Interp.dropOperandTemps MojoGrimoire.Interp.dropPendingArgs MojoGrimoire.Interp.loadPending
*Rule: a getter that raises.* The getter of a subscript read late runs
once every operand of its operation is evaluated. When it raises, the
operation takes none of its operands, so the values made for them are
destroyed before the error goes on. What the getter and its index use
last dies first (`releasing`). Those already built or copied for the
operation die next, the last made first. The elements of one literal
die in their order. Then the values die that the evaluation of the other
operands made, again the last made first. Appendix A lists the values that
are not destroyed yet. A value that an earlier getter returned and the
operation has not read yet dies with these. A variable that was still to be
moved keeps its value and dies at the end of its own scope. A getter that
never ran gives up what its index made: in `f(g[0], h[C(3)])`, where
the getter of `g` raises first, `C(3)` dies too, the last made first
(`dropOperandTemps`, `dropPendingArgs`). In
`f([C(1)], e[0])`, where the getter of `e` raises, the list that holds
`C(1)` is already built, and `C(1)` is destroyed before a handler runs. A subscript read late passed
`mut` is read so too, its getter raising or not. When the call it is
passed to raises, its temporary is not stored back. The temporaries die
in reverse order of their making: those of the arguments, the last
argument's first, and then those that their indices hold, the last made
first (`dropBack`, `releasingBacks`). A function, a method, a
construction and a call of a value do so alike.
:::

:::readable MojoGrimoire.Interp.writeBacks
*Definition: writing a temporary back.* Once a call returns and what it
last used has died, the temporary of a subscript read late passed `mut`
is stored back as it says: into the element of an $`\mathsf{Int}` once
its index is read again, or by the setter of its struct. The last such
argument goes first, as Mojo does. When a setter raises, its own
temporary and the temporaries its index holds die first, and then those
of the arguments before it that are not yet stored back.
:::

:::readable MojoGrimoire.Interp.deferTemps MojoGrimoire.Interp.deferMade MojoGrimoire.Interp.operandsReleasing MojoGrimoire.Interp.operandsReleasing.go
*Rule: an element that raises.* The elements of a literal, and the
arguments of a fieldwise construction, are evaluated in order. When one
raises, the values made for those before it die once the parameters of
the function have died, the last made first. The temporaries that the evaluation of an element
filled count among them. In `[mk(4), mk(5)], [mk(6), mk(3)]` where `mk(3)` raises,
the value of `mk(6)` dies first, then those of `mk(5)` and `mk(4)`. In
`f(mk(1), same(mk(2)), num())` where `num` raises, `mk(2)` dies before `mk(1)`. No literal is
built yet, so its elements die one by one.
:::

:::readable MojoGrimoire.Interp.fieldwiseValue
*Fieldwise construction.* Evaluate the arguments in order. Read the
operands in the order given by `fieldRank`, and by their turns, pairing each
with its declared field. A getter whose field takes no copy leaves what it returns to be
read with the other operands, as a call's does. Narrow each value when
storing it in the new struct. When a
getter raises, the values made for the fields are destroyed as those of a
call are.
:::

:::readable MojoGrimoire.Interp.leavingAs
*Rule: an error that leaves a function.* Once the variables of the function have
died, an error of another type than the function raises is converted, by the
conversion of the two types. The new error goes to the caller and the old one
dies.
:::

```pins
MojoGrimoire.Interp.dropPendingArgs 7319063216859860385

MojoGrimoire.Interp.dropOperandTemps 1869360696377196246

MojoGrimoire.Interp.defer 10538568941143521284

MojoGrimoire.Interp.operandsReleasing.go 13098366362770535497

MojoGrimoire.Interp.operandsReleasing 15491036182284008807

MojoGrimoire.Interp.searchTemps 15504678078409695365


MojoGrimoire.Interp.loadOrRelease 1691550328077454758

MojoGrimoire.Interp.dropArg 14872504226718240669

MojoGrimoire.Interp.dropPendingArg 17656190433200578297

MojoGrimoire.Interp.loadPending 12441474497617258018

MojoGrimoire.Interp.fieldwiseValue 4515419377200930558

MojoGrimoire.Interp.dropOnRaise 10060379186764213230

MojoGrimoire.Interp.releasing 13017083573842991659

MojoGrimoire.Interp.dropBack 5711213064110865889

MojoGrimoire.Interp.releasingBacks 17025133808872230240

MojoGrimoire.Interp.writeBacks 11254644653345494047

MojoGrimoire.Interp.leavingAs 8520459017682315356

MojoGrimoire.Interp.deferTemps 1753962617733891058

MojoGrimoire.Interp.deferMade 3690519651471260457
```
