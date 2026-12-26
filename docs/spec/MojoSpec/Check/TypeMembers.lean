import VersoManual
import MojoGrimoire.Check.TypeMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.TypeMembers` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Members of library types where a type stands: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.memberOfApplied MojoGrimoire.Check.libraryKind? MojoGrimoire.Check.libraryMemberError
*Rule: a member that is no type.* Where a type stands, a method or a constant of a type of
the library is `valueAsType`, and `typeMismatch` as a type argument. A method that the type declares several times
is `ambiguousCall`, a field `unknownVariable`, a parameter of a type without its parameters
`arityMismatch`, and any other name `unknownAttribute`:

```
def f(x: Int.MAX): ...          # valueAsType
def g(x: List[Int].pop): ...    # ambiguousCall
def h(x: List.T): ...           # arityMismatch
def k(x: List[Int].size): ...   # unknownAttribute
```

An error in the brackets of the type comes first.
:::

```pins
MojoGrimoire.Check.memberOfApplied 5605930877437300749

MojoGrimoire.Check.libraryKind? 7194185832013883368

MojoGrimoire.Check.libraryMemberError 12233878316733665712
```
