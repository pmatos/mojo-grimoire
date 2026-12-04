import VersoManual
import MojoGrimoire.Check.ElaborationBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Corresponding declarations" =>

:::moduleDocs (fingerprint := "3864673603722107927")
:::

:::readable MojoGrimoire.Check.ValidationPreservation.BodyCheck MojoGrimoire.Check.ValidationPreservation.MemberAction MojoGrimoire.Check.ValidationPreservation.Bodies (fingerprint := "1225437713068803974")
A function has a name and a body. An initializer, method or destructor also has an enclosing struct. A relation between two forms of the program can be established at each such declaration by selecting the same function or struct position. An initializer or destructor contributes a body only when the member is present.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.MemberSim MojoGrimoire.Check.ValidationPreservation.member_sim (fingerprint := "18111507019469389950")
A selected structure member keeps its qualified name when ownership becomes explicit. Field declarations and missing members contribute no body in either form. This rule also covers hand-built declaration orders.
:::
