import VersoManual
import MojoGrimoire.Check.KeepProbes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Probes that read the state" =>

:::moduleDocs
:::

The probes that find a variable, type an operand, or find the places a
value may refer to read the state and change nothing. Each fact below
states that one probe, or a family of probes defined together, leaves the
state as it found it.

:::readable MojoGrimoire.Check.Untouched.findVar_readonly MojoGrimoire.Check.Untouched.formTy_readonly MojoGrimoire.Check.Untouched.sameTy_readonly MojoGrimoire.Check.Untouched.operandTy_readonly
Finding a variable, typing the form of an expression, deciding whether two
operands have the same type, and typing an operand read the state.
:::

:::readable MojoGrimoire.Check.Untouched.placeMutable_readonly MojoGrimoire.Check.Untouched.passedMutable_readonly
Deciding whether a place is mutable, and whether a passed value is
mutable, reads the state.
:::

:::readable MojoGrimoire.Check.Untouched.lateCall_readonly MojoGrimoire.Check.Untouched.lateArgs_readonly MojoGrimoire.Check.Untouched.locOfAs_readonly MojoGrimoire.Check.Untouched.originsOf_readonly MojoGrimoire.Check.Untouched.locOf_readonly MojoGrimoire.Check.Untouched.possibleLocation_readonly MojoGrimoire.Check.Untouched.locsOf_readonly
Finding the places that a call returns a reference to, that its arguments
refer to, that a value refers to, and that it may refer to, reads the
state.
:::

:::readable MojoGrimoire.Check.Untouched.deadCall_readonly MojoGrimoire.Check.Untouched.deadValue_readonly
Identifying a consumed argument of a call and checking a read of
its result leave the state untouched when they succeed.
:::

```pins
MojoGrimoire.Check.Untouched.deadValue_readonly 312275692032009965

MojoGrimoire.Check.Untouched.deadCall_readonly 2381483494468609524

MojoGrimoire.Check.Untouched.findVar_readonly 14019151142121458926

MojoGrimoire.Check.Untouched.formTy_readonly 351535682230109189

MojoGrimoire.Check.Untouched.sameTy_readonly 4064853669816359173

MojoGrimoire.Check.Untouched.operandTy_readonly 14618493139098388151

MojoGrimoire.Check.Untouched.placeMutable_readonly 12739011533291850529

MojoGrimoire.Check.Untouched.passedMutable_readonly 12612847369175138076

MojoGrimoire.Check.Untouched.lateCall_readonly 10870544750919079245

MojoGrimoire.Check.Untouched.lateArgs_readonly 9908188846066613221

MojoGrimoire.Check.Untouched.locOfAs_readonly 3203224011888563895

MojoGrimoire.Check.Untouched.originsOf_readonly 9003792588165608884

MojoGrimoire.Check.Untouched.locOf_readonly 2906093866754226040

MojoGrimoire.Check.Untouched.possibleLocation_readonly 9087665254061141401

MojoGrimoire.Check.Untouched.locsOf_readonly 11665152698244353873
```
