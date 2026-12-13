import VersoManual
import MojoGrimoire.Check.ProgramCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.ProgramCases`
(ADR-2026-11-15-2030). Each block explains a case of the type phase and
pins its fingerprint.
-/

#doc (Manual) "What validation does with a program, case by case" =>

:::moduleDocs
:::

The type phase checks a struct's members, and a program's declarations,
in the order Mojo reports their errors. Each fact below restates one of
those checks one case at a time.

:::readable MojoGrimoire.Check.checkStruct_eq MojoGrimoire.Check.checkTypes_eq MojoGrimoire.Check.memberName_eq MojoGrimoire.Check.addGroup_eq MojoGrimoire.Check.orderedMembers_eq MojoGrimoire.Check.repeatedBefore_eq
A struct's check visits its members by name, each name's declarations in
their order and the names in the order they first appear, so a method
that redefines an earlier one of its name is rejected there. A wrong
operator count or in-place result still calls for resolution of the
repeated signature. Making releases explicit preserves that choice.
After the source members, a `Comparable` struct must supply its strict
order before any default comparison uses it. The struct also meets the
cycle of its fields that no initializer meets, and its copy
initializer when it declares none. A program's check begins with the
names of its structs, then visits its declarations in their order, each
free function's name, its `out` parameters and its signature resolved at
its place, the later functions of its name right after the first one's
body, and last each struct's members.
:::

```pins
MojoGrimoire.Check.checkStruct_eq 14015252172869514818

MojoGrimoire.Check.checkTypes_eq 1751404000240900671

MojoGrimoire.Check.memberName_eq 4086852360592063768

MojoGrimoire.Check.addGroup_eq 15895044526409434409

MojoGrimoire.Check.orderedMembers_eq 17271306112048871861

MojoGrimoire.Check.repeatedBefore_eq 2729590887352099874
```
