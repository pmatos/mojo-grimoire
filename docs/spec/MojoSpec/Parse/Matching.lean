import VersoManual
import MojoGrimoire.Parse.Matching
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The statements with patterns" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.MatchCase MojoGrimoire.Parse.Subject MojoGrimoire.Parse.Subject.isLiteral MojoGrimoire.Parse.asksElements MojoGrimoire.Parse.matchedInPlace MojoGrimoire.Parse.BodyScope.subject
*Rule: the subject.* The subject is evaluated once, before any case. A
variable, or a field of one, is matched where it is. Any other place is held by
a reference. A new value, that of a conditional expression among them, belongs to the `match`, and so does that of `x^`,
which ends `x` only in a case that takes it apart. A field `x.f^` stays where it is,
and is moved when the case moves the name that stands for it.
:::

:::readable MojoGrimoire.Parse.typeSubject?
*Rule: a type is no subject.* The name of a type has no value that a pattern
could look at, so the first pattern that is not `_` rejects the program. A
literal has the error of the comparison `Int == 3`, a name is `typeAsValue`,
`ref a` is an `escapingReference`, and a pattern with parts has the error that
it has for a value without them. The cases `== Int`, which compare types, are
decided before the program runs.
:::

:::readable MojoGrimoire.Parse.Subject.way MojoGrimoire.Parse.Subject.bound MojoGrimoire.Parse.MatchCase.reading MojoGrimoire.Parse.Subject.renamed? MojoGrimoire.Parse.startedAt MojoGrimoire.Parse.movingFrom MojoGrimoire.Parse.BodyScope.runCase
*Rule: the names of a case.* When the tests of a case hold, its names are bound
to their parts: `a` to a reference that cannot change its part, `ref a` to one
that can unless the `match` owns the subject, and `var a` to a copy, or to the
part itself when the case takes the subject apart. For an element that the pattern
has read, `var a` is the value that was read, and moves only when the case has an
`if` clause. When alternatives bind the
names, the parts are those of the side that matched.
:::

:::readable MojoGrimoire.Parse.BodyScope.bindNew MojoGrimoire.Parse.BodyScope.restValue MojoGrimoire.Parse.BodyScope.caseStmt MojoGrimoire.Parse.Subject.unreferable?
*Rule: binding a name.* To name an element, or what a case holds, is a use of
the subject, even when the name is not used, and so is any `var`. A name that
is not used and stands for the whole or for a field is not. When the part is
a new value, as what a `__getitem__` returns, `a` is a variable that cannot
change, and `ref a` is an `escapingReference`. A view that names the rest of a
list only reads a subject that the `match` owns. The name of a view cannot be
assigned to, unless it is declared with `var`. A `var` name of a part that the `match`
takes over holds that value, so it may move on from the name.
:::

:::readable MojoGrimoire.Parse.rejectTwice MojoGrimoire.Parse.choicesOf MojoGrimoire.Parse.BodyScope.matched MojoGrimoire.Parse.casesIn
*Rule: `match`.* The first case whose tests and `if` clause hold runs its
block, and no other does. When none does, the program goes on after the
`match`: it may leave values out. A `match` whose cases cover the type of its
subject always runs one of them, so when each of them returns, so does the
function. A case with an `if` clause covers nothing, but for `if True` after a
pattern that matches every value.

All cases are checked, and first the tests of all of them, before any block. A
name that a pattern binds twice is a `duplicate`.
:::

:::readable MojoGrimoire.Parse.BodyScope.guarded MojoGrimoire.Parse.guardEnd MojoGrimoire.Parse.BodyScope.matchStmt MojoGrimoire.Parse.BodyScope.matchLoop
*Rule: `if case`, `while case` and `guard`.* `if case p = e` runs its first
block when `p` matches the value of `e`, and otherwise what an `if` runs
then. `while case p = e` evaluates `e` before each round, and ends when `p`
does not match. `guard c else:` runs its block when `c` does not hold, and
`guard case p = e else:` when `p` does not match. No way may reach the end of
that block, else the program is rejected with `guardFallsThrough`. The names
of `p` are in scope in the statements after the `guard`.
:::

```pins
MojoGrimoire.Parse.MatchCase 15259623068495634087

MojoGrimoire.Parse.Subject 11003284025215594299

MojoGrimoire.Parse.matchedInPlace 10803160718756271071

MojoGrimoire.Parse.BodyScope.subject 723013807736618185

MojoGrimoire.Parse.Subject.way 7598081485792439799

MojoGrimoire.Parse.Subject.bound 12920995102940290140

MojoGrimoire.Parse.Subject.renamed? 537245234891669982

MojoGrimoire.Parse.BodyScope.runCase 14128228005481139451

MojoGrimoire.Parse.BodyScope.bindNew 14621228303430888552

MojoGrimoire.Parse.BodyScope.restValue 12244172245409342154

MojoGrimoire.Parse.BodyScope.caseStmt 16545421494969475835

MojoGrimoire.Parse.Subject.unreferable? 10926376635059936574

MojoGrimoire.Parse.rejectTwice 3722382254573146072

MojoGrimoire.Parse.BodyScope.matched 11484738088279106522

MojoGrimoire.Parse.casesIn 3361214773564934386

MojoGrimoire.Parse.BodyScope.guarded 4606529796024937350

MojoGrimoire.Parse.guardEnd 11695668256748375974

MojoGrimoire.Parse.BodyScope.matchStmt 7299094213400286139

MojoGrimoire.Parse.BodyScope.matchLoop 4206670066104294586

MojoGrimoire.Parse.Subject.isLiteral 5190928483992426997

MojoGrimoire.Parse.asksElements 9356690033238997604

MojoGrimoire.Parse.MatchCase.reading 3518190733549196576

MojoGrimoire.Parse.startedAt 13949028871877255240

MojoGrimoire.Parse.movingFrom 1130200505191332320

MojoGrimoire.Parse.choicesOf 4364531301694166439

MojoGrimoire.Parse.typeSubject? 4134112183083974885
```
