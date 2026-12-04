import VersoManual
import MojoGrimoire.Check.ElaborationTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Type validity and missing returns" =>

:::moduleDocs (fingerprint := "6142817952512918110")
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Carries MojoGrimoire.Check.ValidationPreservation.same MojoGrimoire.Check.ValidationPreservation.ret MojoGrimoire.Check.ValidationPreservation.seq MojoGrimoire.Check.ValidationPreservation.stepMap MojoGrimoire.Check.ValidationPreservation.loop (fingerprint := "5474893249314961809")
A successful step has a result in both forms. Its correspondence is preserved across consecutive steps and across a traversal in declaration order, including a traversal that terminates early.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Checks MojoGrimoire.Check.ValidationPreservation.located_carries MojoGrimoire.Check.ValidationPreservation.TypeResults (fingerprint := "14181410644369978291")
Corresponding type-valid bodies report the same presence or absence of a missing return. Each missing return acquires the name of its declaration. The ordered list of these reports does not depend on the sequence of destructor instantiations.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.appendMember MojoGrimoire.Check.ValidationPreservation.sameMember MojoGrimoire.Check.ValidationPreservation.step_id MojoGrimoire.Check.ValidationPreservation.struct_carries (fingerprint := "16631170705577951975")
Each selected initializer, method or destructor contributes its missing return in member order. A field or an absent body leaves the accumulated reports alone. This holds for every selected struct, including structs reached in the default order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Sim MojoGrimoire.Check.ValidationPreservation.sim_pure MojoGrimoire.Check.ValidationPreservation.sim_bind MojoGrimoire.Check.ValidationPreservation.sim_carry MojoGrimoire.Check.ValidationPreservation.stepRel MojoGrimoire.Check.ValidationPreservation.sim_loop MojoGrimoire.Check.ValidationPreservation.finish_sim (fingerprint := "12294572133000777381")
Following the same declaration order preserves a relation between the two intermediate results. At each step the relation supplies a corresponding successful continuation.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Structs MojoGrimoire.Check.ValidationPreservation.Acc MojoGrimoire.Check.ValidationPreservation.lowerEntry MojoGrimoire.Check.ValidationPreservation.lowerAcc MojoGrimoire.Check.ValidationPreservation.AccRel (fingerprint := "14303832686145402088")
As declarations are visited, each delayed struct and its member order still refer to the original struct. The two forms retain the same names already visited and the same missing returns.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.types_carry (fingerprint := "11623252947191092785")
If every type-valid body retains its missing-return result when ownership becomes explicit, validation of all declarations succeeds with exactly the original ordered list of missing returns. Both index policies obey this rule.
:::
