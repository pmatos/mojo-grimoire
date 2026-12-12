import VersoManual
import MojoGrimoire.Check.ElaborationTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Type validity and missing returns" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Carries MojoGrimoire.Check.ValidationPreservation.same MojoGrimoire.Check.ValidationPreservation.ret MojoGrimoire.Check.ValidationPreservation.seq MojoGrimoire.Check.ValidationPreservation.stepMap MojoGrimoire.Check.ValidationPreservation.loop
A successful step has a result in both forms. Its correspondence is preserved across consecutive steps and across a traversal in declaration order, including a traversal that terminates early.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Checks MojoGrimoire.Check.ValidationPreservation.located_carries MojoGrimoire.Check.ValidationPreservation.TypeResults
Corresponding type-valid bodies report the same presence or absence of a missing return. Each missing return acquires the name of its declaration. The ordered list of these reports does not depend on the sequence of destructor instantiations.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.checkComparable_eq MojoGrimoire.Check.ValidationPreservation.suppliedMethod_eq
*Theorem.* Elaboration preserves the distinction between declared and
supplied methods, and the result of checking the strict order required
by `Comparable`.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.appendMember MojoGrimoire.Check.ValidationPreservation.sameMember MojoGrimoire.Check.ValidationPreservation.step_id MojoGrimoire.Check.ValidationPreservation.struct_carries
Each selected initializer, method or destructor contributes its missing return in member order. A field or an absent body leaves the accumulated reports alone. This holds for every selected struct, including structs reached in the default order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Sim MojoGrimoire.Check.ValidationPreservation.sim_pure MojoGrimoire.Check.ValidationPreservation.sim_bind MojoGrimoire.Check.ValidationPreservation.sim_carry MojoGrimoire.Check.ValidationPreservation.stepRel MojoGrimoire.Check.ValidationPreservation.sim_loop MojoGrimoire.Check.ValidationPreservation.finish_sim
Following the same declaration order preserves a relation between the two intermediate results. At each step the relation supplies a corresponding successful continuation.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.declFun_eq MojoGrimoire.Check.ValidationPreservation.laterDecl_eq MojoGrimoire.Check.ValidationPreservation.laterDecls_eq
Making ownership explicit keeps which declarations are functions and their names, so it finds the same later function of each name, with the same parameters and result, and reports it the same way.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Structs MojoGrimoire.Check.ValidationPreservation.Acc MojoGrimoire.Check.ValidationPreservation.lowerEntry MojoGrimoire.Check.ValidationPreservation.lowerAcc MojoGrimoire.Check.ValidationPreservation.AccRel
As declarations are visited, each delayed struct and its member order still refer to the original struct. The two forms retain the same names already visited and the same missing returns.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.types_carry
If every type-valid body retains its missing-return result when ownership becomes explicit, validation of all declarations succeeds with exactly the original ordered list of missing returns. Both index policies obey this rule.
:::

```pins
MojoGrimoire.Check.ValidationPreservation.declFun_eq 15397903278325221766

MojoGrimoire.Check.ValidationPreservation.laterDecl_eq 5101369292897055391

MojoGrimoire.Check.ValidationPreservation.laterDecls_eq 3732288856941981560

MojoGrimoire.Check.ValidationPreservation.Carries 12896157461522107162

MojoGrimoire.Check.ValidationPreservation.same 13026970734880063133

MojoGrimoire.Check.ValidationPreservation.ret 2612254926183652722

MojoGrimoire.Check.ValidationPreservation.seq 3854303995655340507

MojoGrimoire.Check.ValidationPreservation.stepMap 6032203384237431332

MojoGrimoire.Check.ValidationPreservation.loop 9081193366631238712

MojoGrimoire.Check.ValidationPreservation.Checks 15216385126617920464

MojoGrimoire.Check.ValidationPreservation.located_carries 9152823554990897261

MojoGrimoire.Check.ValidationPreservation.TypeResults 9012782592517340254

MojoGrimoire.Check.ValidationPreservation.appendMember 4067327476481338556

MojoGrimoire.Check.ValidationPreservation.sameMember 12651877833991468826

MojoGrimoire.Check.ValidationPreservation.step_id 8911630468823437260

MojoGrimoire.Check.ValidationPreservation.struct_carries 15148534604302694326

MojoGrimoire.Check.ValidationPreservation.Sim 2164201422739013749

MojoGrimoire.Check.ValidationPreservation.sim_pure 10455877404292598963

MojoGrimoire.Check.ValidationPreservation.sim_bind 14118440541082804706

MojoGrimoire.Check.ValidationPreservation.sim_carry 632261287814378138

MojoGrimoire.Check.ValidationPreservation.stepRel 6298898317536638460

MojoGrimoire.Check.ValidationPreservation.sim_loop 1879091817649417788

MojoGrimoire.Check.ValidationPreservation.finish_sim 11388657189005337827

MojoGrimoire.Check.ValidationPreservation.Structs 9882010080392712142

MojoGrimoire.Check.ValidationPreservation.Acc 8591935807438572557

MojoGrimoire.Check.ValidationPreservation.lowerEntry 7733338589407571627

MojoGrimoire.Check.ValidationPreservation.lowerAcc 2899449675204440332

MojoGrimoire.Check.ValidationPreservation.AccRel 14520349435934777920

MojoGrimoire.Check.ValidationPreservation.types_carry 8726698036767059975

MojoGrimoire.Check.ValidationPreservation.checkComparable_eq 17428799039969201737

MojoGrimoire.Check.ValidationPreservation.suppliedMethod_eq 11000780080401649466
```
