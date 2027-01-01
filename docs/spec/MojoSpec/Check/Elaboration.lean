import VersoManual
import MojoGrimoire.Check.Elaboration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking source and explicit code" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkSource MojoGrimoire.Check.checkSource_eq
An accepted source program yields the form with ownership made explicit that was used for instantiation. Rejection retains the original location and error.
:::

:::readable MojoGrimoire.Check.checkElaborated
Validation of an explicit program uses its supplied terms for typing, ownership and instantiation, with each move written as the transfer of its variable. Every inserted destruction participates in the type and ownership rules.
:::

:::readable MojoGrimoire.Check.DeclPreservation.variant_eq MojoGrimoire.Check.DeclPreservation.findStruct_eq MojoGrimoire.Check.DeclPreservation.copyingOf_eq MojoGrimoire.Check.DeclPreservation.namesOneOf_eq MojoGrimoire.Check.DeclPreservation.orphansOf_eq MojoGrimoire.Check.DeclPreservation.holdsGiven_eq MojoGrimoire.Check.DeclPreservation.equatable_eq
Making ownership explicit selects the same struct declarations with their
bodies made explicit. A construction retains its choice of initializer.
All types retain their copy policy and their
conformance to `Equatable`, and what extensions give them.
:::

:::readable MojoGrimoire.Check.DeclPreservation.equalityEvents_eq MojoGrimoire.Check.DeclPreservation.derivedEqualities_eq
Derived equality keeps the same field requirements, nested comparisons and
iteration errors in the same instantiation order in both forms.
:::

:::readable MojoGrimoire.Check.destructorOf_elabProgram MojoGrimoire.Check.synthesizedDestructors_elabProgram
Making ownership explicit preserves destructor selection for every type. A struct keeps its name, fields and explicitly declared destructor, if present. Its synthesized destructor calls the same field destructors in the same order.
:::

:::readable MojoGrimoire.Check.checkInstBodies_elaborateSource
Instantiation gives the same verdict for a source program and its explicit form in both index modes, including the location of every rejection.
:::

:::readable MojoGrimoire.Check.checkTiers_edged
The bodies in which each way out of a call that raises is explicit matter only to a program with values that must be destroyed by a call.
:::

:::readable MojoGrimoire.Check.checkElaborated_of_fixed
If making ownership explicit leaves a program identical, and no value in it must be destroyed by a call, the full verdict of its explicit form agrees with the verdict of its source, including the location and error of a rejection.
:::

```pins
MojoGrimoire.Check.DeclPreservation.findStruct_eq 10585457593406392537

MojoGrimoire.Check.DeclPreservation.copyingOf_eq 105253443576116687

MojoGrimoire.Check.DeclPreservation.equatable_eq 3726242616892581737

MojoGrimoire.Check.checkSource 3862711915650792949

MojoGrimoire.Check.checkSource_eq 675990494247098976

MojoGrimoire.Check.checkElaborated 17702760497752189968

MojoGrimoire.Check.destructorOf_elabProgram 12038320931965133889

MojoGrimoire.Check.synthesizedDestructors_elabProgram 227285586620334321

MojoGrimoire.Check.checkInstBodies_elaborateSource 3235830218220014768

MojoGrimoire.Check.checkElaborated_of_fixed 8337810269919010055

MojoGrimoire.Check.DeclPreservation.equalityEvents_eq 15685505588345282597

MojoGrimoire.Check.DeclPreservation.derivedEqualities_eq 7035812983284099252

MojoGrimoire.Check.DeclPreservation.variant_eq 3030349691411135262

MojoGrimoire.Check.checkTiers_edged 13346006944349524541

MojoGrimoire.Check.DeclPreservation.namesOneOf_eq 16621815758145697048

MojoGrimoire.Check.DeclPreservation.orphansOf_eq 14641576193395959163

MojoGrimoire.Check.DeclPreservation.holdsGiven_eq 4124296099218806026

```
