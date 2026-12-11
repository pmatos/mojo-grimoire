import VersoManual
import MojoGrimoire.Check.ElaborationTempPrefix
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking generated temporary declarations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.newState MojoGrimoire.Check.TempPrefixPreservation.FreshFrom MojoGrimoire.Check.TempPrefixPreservation.fresh_source_params MojoGrimoire.Check.TempPrefixPreservation.Allocates.next_fresh
Start at a counter for which no variable in scope already uses that or a higher temporary number. Ordinary source parameters satisfy this requirement. New blank cells appear ahead of the existing variables, with the most recently declared first. Every number at or beyond the resulting counter remains fresh.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.push_after MojoGrimoire.Check.TempPrefixPreservation.declare_blank MojoGrimoire.Check.TempPrefixPreservation.tempDecls_checked
Introducing a fresh blank local requires an admissible type. A sequence of generated declarations establishes exactly the corresponding sequence of vacant owned slots, preserving the original variables underneath. The first such declaration clears the preceding operand changes.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.declarable_not_hidden MojoGrimoire.Check.TempPrefixPreservation.issued_declarable
In source, an admissible type cannot contain a name hidden by a value, even inside a list or array. Acceptance of the source declarations supplies the admissible type for every generated temporary origin.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.HasPrefix MojoGrimoire.Check.TempPrefixPreservation.raw_prefix MojoGrimoire.Check.TempPrefixPreservation.statement_prefix
During temporary naming, each statement becomes a sequence of blank declarations followed by one rewritten statement. At a conditional or loop this immediate sequence belongs to the condition. Nested blocks retain their own temporary declarations.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.ChecksPrefix MojoGrimoire.Check.TempPrefixPreservation.generated_prefix_checks MojoGrimoire.Check.TempPrefixPreservation.checkedSource_prefix
For any accepted source program and fresh starting counter, every declaration in this immediate sequence succeeds in the declaration environment of the actual explicit program. Checking the sequence and the rewritten statement gives exactly the verdict of that one statement in the state containing the blank cells. The rewritten statement itself still has to meet its ordinary rules.
:::

```pins
MojoGrimoire.Check.TempPrefixPreservation.newState 15013790720294845054

MojoGrimoire.Check.TempPrefixPreservation.FreshFrom 1821851753814062343

MojoGrimoire.Check.TempPrefixPreservation.fresh_source_params 16067529678831752426

MojoGrimoire.Check.TempPrefixPreservation.Allocates.next_fresh 14715623042723246116

MojoGrimoire.Check.TempPrefixPreservation.push_after 14611792367901405266

MojoGrimoire.Check.TempPrefixPreservation.declare_blank 13598132444402711224

MojoGrimoire.Check.TempPrefixPreservation.tempDecls_checked 3650339463285610009

MojoGrimoire.Check.TempPrefixPreservation.declarable_not_hidden 9501670743802797672

MojoGrimoire.Check.TempPrefixPreservation.issued_declarable 6656333367565933709

MojoGrimoire.Check.TempPrefixPreservation.HasPrefix 6411060130233030211

MojoGrimoire.Check.TempPrefixPreservation.raw_prefix 7302473453740033821

MojoGrimoire.Check.TempPrefixPreservation.statement_prefix 47850727992880179

MojoGrimoire.Check.TempPrefixPreservation.ChecksPrefix 14282238956739523754

MojoGrimoire.Check.TempPrefixPreservation.generated_prefix_checks 3821526896988293683

MojoGrimoire.Check.TempPrefixPreservation.checkedSource_prefix 9891142389745002297
```
