import VersoManual
import MojoGrimoire.Soundness.Runs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Runs and the machine they leave" =>

:::moduleDocs (fingerprint := "13407126170314758863")
:::

A run can be described by the whole machine it leaves: its store and the lines it has printed. The order of two runs then shows in what they print as well as in what they write. Such a description says what a run that succeeds gives and leaves; a run may also stop for lack of fuel or stack, or at an index out of bounds, at any step, but it does not `return` and it is never stuck.

:::readable MojoGrimoire.Soundness.RunEnd MojoGrimoire.Soundness.RunsAs (fingerprint := "16287292170236021340")
*Definition: a run described by its machine.* A computation, run from a machine at any stack depth, gives back every level it took and meets the postcondition on its result and the machine it leaves, or runs out of fuel or stack, or stops at an index out of bounds.
:::

:::readable MojoGrimoire.Soundness.RunsAs.pure MojoGrimoire.Soundness.RunsAs.bind MojoGrimoire.Soundness.RunsAs.weaken MojoGrimoire.Soundness.RunsAs.nested (fingerprint := "5793638781104074260")
A value given at once meets a postcondition that holds of it and of the machine. Of two computations in sequence, the second runs from the machine the first leaves. A postcondition can forget details. Taking stack levels for a computation keeps what it meets.
:::

:::readable MojoGrimoire.Soundness.ReadOnly.runs MojoGrimoire.Soundness.ReadOnly.bindRuns (fingerprint := "10483073341235172098")
A read-only computation leaves the machine as it was, and passes its result to what follows, from the same machine.
:::

:::readable MojoGrimoire.Soundness.RunsAs.executes MojoGrimoire.Soundness.Executes.runs (fingerprint := "17543043299977283638")
A run described by the machine it leaves is described by the store it leaves, and the converse holds for a postcondition that sees only the store.
:::
