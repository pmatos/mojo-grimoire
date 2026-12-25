import VersoManual
import MojoGrimoire.Core.Pattern
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Patterns and types with cases" =>

:::moduleDocs
:::

A *pattern* says which values it matches and gives names to their parts. The
statements that take one are `match`, `if case`, `while case` and `guard
case`. What a pattern tests depends on the type of the value that it is
matched with, the *subject*, so a pattern keeps its written form until that
type is known. The names of this section are written so that no program can
spell them.

:::readable MojoGrimoire.Core.BindingKind MojoGrimoire.Core.BindingKind.part MojoGrimoire.Core.BindingKind.callee MojoGrimoire.Core.BindingKind.keyword MojoGrimoire.Core.BindingKind.all
*Definition: how a pattern binds a name.* A name `a` alone is a reference to
its part of the subject, through which the part cannot change. `ref a` is a
reference through which it can, where the subject can. `var a` is a variable
of its own.
:::

:::readable MojoGrimoire.Core.patternName? MojoGrimoire.Core.bindName MojoGrimoire.Core.binderOf? MojoGrimoire.Core.binders
*Definition: the declarations of names.* The names of a pattern are declared,
in the order of the text, at the start of the block that sees them, or right
after a `guard case`. The $`i`th declaration binds its name to the $`i`th named
part of the subject.
:::

:::readable MojoGrimoire.Core.BindingWay MojoGrimoire.Core.Rest MojoGrimoire.Core.Part
*Definition: the parts of a subject.* A named part has a number, a kind, a
place inside the subject, and the type of that place. The name after the `*`
of a list pattern has a *rest*, the elements from an index up to another. A
name refers to its part, copies it, or takes it: then the part has already
moved out of the subject.

The part also says whether to name it is a use of the subject. It is for an
element of a tuple or a list and for what a case holds, and not for the whole
subject or a field alone.
:::

:::readable MojoGrimoire.Core.caseCondition
*Definition: the condition of a case.* The `if` clause of a case is evaluated
after its names are bound, so it can use them.
:::

:::readable MojoGrimoire.Core.fieldPattern MojoGrimoire.Core.patternField?
*Definition: patterns of fields.* `S(x=p)` matches a struct `S` whose field `x`
matches the pattern `p`.
:::

:::readable MojoGrimoire.Core.CaseFault MojoGrimoire.Core.CaseFault.callee MojoGrimoire.Core.caseFault?
*Definition: faults of a pattern or a case.* A pattern is wrong when it is no
pattern or fits no value of the type, when it names a case or a field that the
type does not have, when it writes a value or an unknown name where a type
stands, or when it binds a reference to a new value that is used by value. A
case `.c` is wrong where no type is expected.
:::

:::readable MojoGrimoire.Core.isMatchHead MojoGrimoire.Core.fallsCall
*Definition: statements with patterns.* `match` stands for the choice between
its cases, and `if case p = e`, `while case p = e` and `guard case p = e` ask
whether one pattern matches. `guard c` asks for a condition. The block of a
`guard` ends in a mark that no way through the program may reach.
:::

:::readable MojoGrimoire.Core.CaseType MojoGrimoire.Core.CaseType.isNamed MojoGrimoire.Core.tagField MojoGrimoire.Core.heldPrefix MojoGrimoire.Core.isHeldField MojoGrimoire.Core.isCaseField MojoGrimoire.Core.caseField MojoGrimoire.Core.isFieldOfCase
*Definition: types with cases.* An `enum` is a type whose values are its
cases. A value of a `union` has one of its cases and holds the values that the
case declares. Such a type is a struct with hidden fields: one tells the case
by its number, in the order of the declaration, and each value that a case
holds has a field, which is empty while the value has another case. A pattern may
name the type without its arguments.
:::

:::readable MojoGrimoire.Core.caseHolder?
*Rule: the parts of a `union` are not told apart.* What the cases of a `union`
hold counts as one place for the rule that a changing reference excludes
others: a reference to one such part is a reference to the whole value.
:::

:::readable MojoGrimoire.Core.caseOfExpected
*Definition: cases of the expected type.* `.c` and `.c(e)` name a case of the
type that is expected where they stand. `.c` is written the same as any other
member of that type, such as `.uint32` where a `DType` is expected.
:::

:::readable MojoGrimoire.Core.makeCall MojoGrimoire.Core.makerBody MojoGrimoire.Core.heldBy? MojoGrimoire.Core.caseKey MojoGrimoire.Core.isMakerBody MojoGrimoire.Core.payloadName
*Definition: making a value of a case.* `E.c` or `U.c(e)` calls a static
method of the type, which moves its arguments into the value. They cannot be
given by keyword, as a case names no value that it holds.
:::

```pins

MojoGrimoire.Core.BindingKind 7083464584018769616

MojoGrimoire.Core.BindingKind.part 17326478332691238164

MojoGrimoire.Core.BindingKind.callee 2266411610459939006

MojoGrimoire.Core.BindingKind.keyword 1697112244896218297

MojoGrimoire.Core.BindingKind.all 17147400464728775634

MojoGrimoire.Core.patternName? 10224100153177854837

MojoGrimoire.Core.bindName 4590773147638882033

MojoGrimoire.Core.binderOf? 2376253534021809899

MojoGrimoire.Core.binders 7446730006036136263

MojoGrimoire.Core.BindingWay 3708117753622793321

MojoGrimoire.Core.Rest 10323244175587343364

MojoGrimoire.Core.Part 6412107584707763368

MojoGrimoire.Core.caseCondition 3958764315839857559

MojoGrimoire.Core.fieldPattern 17481516239777831733

MojoGrimoire.Core.patternField? 4787498032175219623

MojoGrimoire.Core.CaseFault 4847794584480636434

MojoGrimoire.Core.CaseFault.callee 7000784546744678155

MojoGrimoire.Core.caseFault? 11782132654886438250

MojoGrimoire.Core.isMatchHead 1617599730227975717

MojoGrimoire.Core.fallsCall 4862291449398121386

MojoGrimoire.Core.CaseType 4999397057539454074

MojoGrimoire.Core.tagField 15108653572141817328

MojoGrimoire.Core.heldPrefix 8466431561783682322

MojoGrimoire.Core.isHeldField 13932444773265479499

MojoGrimoire.Core.isCaseField 9019877815999209469

MojoGrimoire.Core.caseField 6951601145420097816

MojoGrimoire.Core.isFieldOfCase 2775812934955449556

MojoGrimoire.Core.caseHolder? 15969279774891136511

MojoGrimoire.Core.caseOfExpected 3978119477474947723

MojoGrimoire.Core.makeCall 8012913618961507472

MojoGrimoire.Core.makerBody 5792374603460005433

MojoGrimoire.Core.isMakerBody 12110886150726965679

MojoGrimoire.Core.payloadName 4846414047285020767

MojoGrimoire.Core.CaseType.isNamed 2779380268982798731

MojoGrimoire.Core.heldBy? 3565530082389256034

MojoGrimoire.Core.caseKey 681823619641862424
```
