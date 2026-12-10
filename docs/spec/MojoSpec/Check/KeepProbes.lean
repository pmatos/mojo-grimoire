import VersoManual
import MojoGrimoire.Check.KeepProbes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Probes that read the state" =>

:::moduleDocs (fingerprint := "12007531504577610423")
:::

The probes that find a variable, type an operand, or find the places a
value may refer to read the state and change nothing. Each fact below
states that one probe, or a family of probes defined together, leaves the
state as it found it.

:::readable MojoGrimoire.Check.Untouched.findVar_readonly MojoGrimoire.Check.Untouched.formTy_readonly MojoGrimoire.Check.Untouched.sameTy_readonly MojoGrimoire.Check.Untouched.operandTy_readonly (fingerprint := "17257909477055809602")
Finding a variable, typing the form of an expression, deciding whether two
operands have the same type, and typing an operand read the state.
:::

:::readable MojoGrimoire.Check.Untouched.placeMutable_readonly MojoGrimoire.Check.Untouched.passedMutable_readonly (fingerprint := "15213401661538918994")
Deciding whether a place is mutable, and whether a passed value is
mutable, reads the state.
:::

:::readable MojoGrimoire.Check.Untouched.lateCall_readonly MojoGrimoire.Check.Untouched.lateArgs_readonly MojoGrimoire.Check.Untouched.locOfAs_readonly MojoGrimoire.Check.Untouched.originsOf_readonly MojoGrimoire.Check.Untouched.locOf_readonly MojoGrimoire.Check.Untouched.possibleLocation_readonly MojoGrimoire.Check.Untouched.locsOf_readonly (fingerprint := "3841631650889950863")
Finding the places that a call returns a reference to, that its arguments
refer to, that a value refers to, and that it may refer to, reads the
state.
:::
