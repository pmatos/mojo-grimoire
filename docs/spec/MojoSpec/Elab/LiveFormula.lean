import VersoManual
import MojoGrimoire.Elab.LiveFormula
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LiveFormula`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Formulas over the live slots: readable blocks" =>

:::moduleDocs
:::

The slots live before a statement depend on those live after it. A formula
says, of the slots live after a statement, whether some fact holds, so that
the slots live before it can be read off once those after it are known.

:::readable MojoGrimoire.Elab.LiveAtom.Target
*Definition.* Five destinations supply sets of live slots. An ordinary
step continues with the next statement. Each of the four ways out of a body
(`MojoGrimoire.Core.Way`) goes to a destination of its own: after the
innermost loop, at its next test, where a handler or a cleanup starts, or
out of the function. Each of these atoms
denotes a whole set, including slots the statement never mentions.
:::

:::readable MojoGrimoire.Elab.LiveAtom MojoGrimoire.Elab.LiveAtom.beq MojoGrimoire.Elab.LiveAtom.eq_of_beq MojoGrimoire.Elab.LiveAtom.eval MojoGrimoire.Elab.LiveAtom.eval_mem
*Definition: facts.* A fact about the slots live after a statement says
that a place is among them, or that one of them, outside a known list of
places, lies in a given variable at a given path. Two facts are compared
field by field.
:::

:::readable MojoGrimoire.Elab.LiveFm MojoGrimoire.Elab.LiveFm.evalBy MojoGrimoire.Elab.LiveFm.eval MojoGrimoire.Elab.LiveFm.restrict MojoGrimoire.Elab.LiveFm.restrict_evalBy MojoGrimoire.Elab.LiveFm.beq MojoGrimoire.Elab.LiveFm.eq_of_beq MojoGrimoire.Elab.LiveFm.node MojoGrimoire.Elab.LiveFm.node_evalBy MojoGrimoire.Elab.LiveFm.ite MojoGrimoire.Elab.LiveFm.ite_evalBy
*Definition: formulas.* A formula is a constant or a test of a fact,
with a formula for each outcome. Combining two formulas (`ite`) tests each
fact once on each path: once a fact is tested, the formulas below know its
value (`restrict`), and a test whose outcomes are the same formula (`beq`) is dropped (`node`).
These steps keep the value of a formula.
:::

:::readable MojoGrimoire.Elab.LiveFm.atom MojoGrimoire.Elab.LiveFm.neg MojoGrimoire.Elab.LiveFm.conj MojoGrimoire.Elab.LiveFm.disj MojoGrimoire.Elab.LiveFm.any MojoGrimoire.Elab.LiveFm.subst MojoGrimoire.Elab.LiveFm.subst_evalBy MojoGrimoire.Elab.LiveFm.lit_evalBy MojoGrimoire.Elab.LiveFm.atom_evalBy MojoGrimoire.Elab.LiveFm.neg_evalBy MojoGrimoire.Elab.LiveFm.conj_evalBy MojoGrimoire.Elab.LiveFm.disj_evalBy MojoGrimoire.Elab.LiveFm.any_evalBy MojoGrimoire.Elab.LiveFm.eval_lit MojoGrimoire.Elab.LiveFm.eval_atom MojoGrimoire.Elab.LiveFm.eval_neg MojoGrimoire.Elab.LiveFm.eval_conj MojoGrimoire.Elab.LiveFm.eval_disj MojoGrimoire.Elab.LiveFm.eval_any
*Definition: the connectives.* A fact, the negation, the conjunction and
the disjunction of formulas, and the disjunction of a list, each with the
value its name says. Replacing each fact of a formula by a formula
(`subst`) gives the value the replacements give the facts.
:::

:::readable MojoGrimoire.Elab.LiveSum.lookup_eq_none MojoGrimoire.Elab.LiveSum.lookup_map_snd MojoGrimoire.Elab.LiveSum.lookup_append_none MojoGrimoire.Elab.LiveSum.lookup_append_some MojoGrimoire.Elab.LiveSum.lookup_filter
*Lemma: looking up a place.* In a list that gives formulas to places, the
first entry of a place counts. A place with no entry has no formula. Mapping
the formulas maps the one found, joining two lists finds the entry of the first
that has one, and leaving out the entries of some places keeps those of the
others.
:::

```pins
MojoGrimoire.Elab.LiveAtom 9957524874701198239

MojoGrimoire.Elab.LiveAtom.beq 17971005665134417515

MojoGrimoire.Elab.LiveAtom.eq_of_beq 12568437286982570716

MojoGrimoire.Elab.LiveAtom.eval 14624906069337007846

MojoGrimoire.Elab.LiveAtom.eval_mem 11089054094209190416

MojoGrimoire.Elab.LiveFm 1386243607423930255

MojoGrimoire.Elab.LiveFm.evalBy 5048756721782435390

MojoGrimoire.Elab.LiveFm.eval 16979009098353861068

MojoGrimoire.Elab.LiveFm.restrict 16606720392430139653

MojoGrimoire.Elab.LiveFm.restrict_evalBy 3133180029744539783

MojoGrimoire.Elab.LiveFm.node 6545977084401538968

MojoGrimoire.Elab.LiveFm.node_evalBy 16504534846096648720

MojoGrimoire.Elab.LiveFm.ite 8539120144772005128

MojoGrimoire.Elab.LiveFm.ite_evalBy 3680500221278747909

MojoGrimoire.Elab.LiveFm.atom 4398489119882120378

MojoGrimoire.Elab.LiveFm.neg 972123853614592347

MojoGrimoire.Elab.LiveFm.conj 2231771149240014884

MojoGrimoire.Elab.LiveFm.disj 16361477048984944651

MojoGrimoire.Elab.LiveFm.any 6770379959064585542

MojoGrimoire.Elab.LiveFm.subst 4688038516846118067

MojoGrimoire.Elab.LiveFm.subst_evalBy 5659637585655935730

MojoGrimoire.Elab.LiveFm.lit_evalBy 4162351898505495552

MojoGrimoire.Elab.LiveFm.atom_evalBy 15025371732623303890

MojoGrimoire.Elab.LiveFm.neg_evalBy 2943404703977754136

MojoGrimoire.Elab.LiveFm.conj_evalBy 14171214272206479275

MojoGrimoire.Elab.LiveFm.disj_evalBy 9002194211138865695

MojoGrimoire.Elab.LiveFm.any_evalBy 6277451560239331083

MojoGrimoire.Elab.LiveFm.eval_lit 1046717645993423434

MojoGrimoire.Elab.LiveFm.eval_atom 17399551242871071228

MojoGrimoire.Elab.LiveFm.eval_neg 16126958831082813078

MojoGrimoire.Elab.LiveFm.eval_conj 8586983695029022778

MojoGrimoire.Elab.LiveFm.eval_disj 9605649267778068610

MojoGrimoire.Elab.LiveFm.eval_any 8709409156369606939

MojoGrimoire.Elab.LiveAtom.Target 16207644965929737959

MojoGrimoire.Elab.LiveSum.lookup_eq_none 13623932715468766734

MojoGrimoire.Elab.LiveSum.lookup_map_snd 17465202684567838344

MojoGrimoire.Elab.LiveSum.lookup_append_none 13454801500724803945

MojoGrimoire.Elab.LiveSum.lookup_append_some 17425468512602771621

MojoGrimoire.Elab.LiveSum.lookup_filter 6622928933762198401

MojoGrimoire.Elab.LiveFm.beq 7491183357433230990

MojoGrimoire.Elab.LiveFm.eq_of_beq 14671638676260834166
```
