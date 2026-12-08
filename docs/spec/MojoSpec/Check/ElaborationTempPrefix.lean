import VersoManual
import MojoGrimoire.Check.ElaborationTempPrefix
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking generated temporary declarations" =>

:::moduleDocs (fingerprint := "15785060959102928472")
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.newState MojoGrimoire.Check.TempPrefixPreservation.FreshFrom MojoGrimoire.Check.TempPrefixPreservation.fresh_source_params MojoGrimoire.Check.TempPrefixPreservation.Allocates.next_fresh (fingerprint := "18241509722877727707")
Start at a counter for which no variable in scope already uses that or a higher temporary number. Ordinary source parameters satisfy this requirement. New blank cells appear ahead of the existing variables, with the most recently declared first. Every number at or beyond the resulting counter remains fresh.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.push_after MojoGrimoire.Check.TempPrefixPreservation.declare_blank MojoGrimoire.Check.TempPrefixPreservation.tempDecls_checked (fingerprint := "1178755258559849704")
Introducing a fresh blank local requires an admissible type. A sequence of generated declarations establishes exactly the corresponding sequence of vacant owned slots, preserving the original variables underneath. The first such declaration clears the preceding operand changes.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.declarable_not_hidden MojoGrimoire.Check.TempPrefixPreservation.issued_declarable (fingerprint := "16697288380686106030")
In source, an admissible type cannot contain a name hidden by a value, even inside a list or array. Acceptance of the source declarations supplies the admissible type for every generated temporary origin.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.HasPrefix MojoGrimoire.Check.TempPrefixPreservation.raw_prefix MojoGrimoire.Check.TempPrefixPreservation.statement_prefix (fingerprint := "13931315870939236197")
During temporary naming, each statement becomes a sequence of blank declarations followed by one rewritten statement. At a conditional or loop this immediate sequence belongs to the condition. Nested blocks retain their own temporary declarations.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.ChecksPrefix MojoGrimoire.Check.TempPrefixPreservation.generated_prefix_checks MojoGrimoire.Check.TempPrefixPreservation.checkedSource_prefix (fingerprint := "6318737147342870208")
For any accepted source program and fresh starting counter, every declaration in this immediate sequence succeeds in the declaration environment of the actual explicit program. Checking the sequence and the rewritten statement gives exactly the verdict of that one statement in the state containing the blank cells. The rewritten statement itself still has to meet its ordinary rules.
:::
