import VersoManual
import MojoGrimoire.Check.ElaborationBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Corresponding declarations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ValidationPreservation.BodyCheck MojoGrimoire.Check.ValidationPreservation.MemberAction MojoGrimoire.Check.ValidationPreservation.Bodies
A function has a name and a body. An initializer, method or destructor also has an enclosing struct. A relation between two forms of the program can be established at each such declaration by selecting the same function or struct position. An initializer or destructor contributes a body only when the member is present.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.MemberSim MojoGrimoire.Check.ValidationPreservation.member_sim
A selected structure member keeps its qualified name when ownership becomes explicit. Field declarations and missing members contribute no body in either form. This rule also covers hand-built declaration orders.
:::

```pins
MojoGrimoire.Check.ValidationPreservation.BodyCheck 12931374968078323104

MojoGrimoire.Check.ValidationPreservation.MemberAction 656424865503780204

MojoGrimoire.Check.ValidationPreservation.Bodies 15874919229946545567

MojoGrimoire.Check.ValidationPreservation.MemberSim 13766374057948710444

MojoGrimoire.Check.ValidationPreservation.member_sim 17010137776803346151
```
