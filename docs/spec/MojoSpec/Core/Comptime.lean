import VersoManual
import MojoGrimoire.Core.Comptime
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a program declares at compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.CtKind MojoGrimoire.Core.CtKind.byPosition MojoGrimoire.Core.CtParam MojoGrimoire.Core.CtSig
*Definition: parameters in brackets.* A function, a method or a struct may
have parameters in brackets, which take values or types that are known
before the program runs. After the `:` of a parameter stand the traits that
its type must have, or the type of its value. A parameter takes its argument
by position or by name (`either`), by position only when it stands before a `/` (`positional`), by name only when it stands after `*`
(`keyword`), only from the types of the arguments of a call when it stands
before `//` (`inferred`), or it takes all the arguments that are left,
`*ns: Int` (`variadic`). A claim after `where` must hold for the arguments
given. For example, `def f[n: Int, *, b: Bool = True](x: Int) where n > 0`
declares one function for each value of `n` above zero and of `b`. A struct may
also have traits under a condition, `struct B[n: Int](K where n > 0)`.
:::

:::readable MojoGrimoire.Core.CtConst MojoGrimoire.Core.constName?
*Definition: constants.* `comptime N = e` gives a name to what `e` is at
compile time: a value, a type or a function. It stands in the file, in a
struct, a trait or a block. In a trait it may leave out the value, which
each struct with the trait then gives, and
`comptime E: K & L` asks for a type with the traits `K` and `L`. A constant may have parameters of its
own, `comptime Twice[n: Int] = 2 * n`.
:::

:::readable MojoGrimoire.Core.madeMark MojoGrimoire.Core.madeConstant
*Definition: made constants.* A value of a struct that a constant or a default
value makes is a construction with a mark that no program can write, followed
by the values of the fields. Its type may be written before it. It runs no initializer that the program declares.
:::

:::readable MojoGrimoire.Core.signatureKey MojoGrimoire.Core.constMark MojoGrimoire.Core.ctIfCall MojoGrimoire.Core.ctForCall MojoGrimoire.Core.ctAssertCall MojoGrimoire.Core.ctValueCall MojoGrimoire.Core.expectedMember MojoGrimoire.Core.typeCall MojoGrimoire.Core.typeValue
*Definition: marks of compile time.* The abstract syntax writes the
constructs of compile time as those of the running program under a mark that
no program can write. `comptime if c` is an `if` with the condition
`$ctif(c)`, and `comptime for x in e` a loop over `$ctfor(e)`.
`comptime assert c, m` is the call `$ctassert(c, m)`, and `comptime (e)` is
`$ct(e)`. A type that stands where a value is expected, as in
`comptime L = List[Int]`, is the argument of `$type`. `.uint32`, a member
of the type that is expected where it stands, is `$expected` of its name. The parameters of a
declaration are kept under its name, `S.m` for the method `m` of `S`, with
the number of the earlier declarations of that name when there are any.
:::

:::readable MojoGrimoire.Core.constantMaker MojoGrimoire.Core.isConstantMaker
A constant that holds values of structs is there as a whole when it is used: none of its parts moves.
:::

```pins
MojoGrimoire.Core.CtKind 2703038651096093944

MojoGrimoire.Core.CtParam 16437357331047311460

MojoGrimoire.Core.CtSig 13527693597155086180

MojoGrimoire.Core.CtConst 16758238830417068962

MojoGrimoire.Core.constName? 10412744563743000495

MojoGrimoire.Core.signatureKey 13464217071499952421

MojoGrimoire.Core.constMark 13358315052156764095

MojoGrimoire.Core.ctIfCall 7321330746618259742

MojoGrimoire.Core.ctForCall 11569050338752756164

MojoGrimoire.Core.ctAssertCall 8134219251692877816

MojoGrimoire.Core.ctValueCall 504861420737984042

MojoGrimoire.Core.typeCall 3569153324823646529

MojoGrimoire.Core.typeValue 8347281288832622006

MojoGrimoire.Core.expectedMember 4786348529380023397

MojoGrimoire.Core.madeMark 9349384147257307921

MojoGrimoire.Core.madeConstant 13143716446561179877

MojoGrimoire.Core.CtKind.byPosition 8908560147348273189

MojoGrimoire.Core.constantMaker 10917929234038287739

MojoGrimoire.Core.isConstantMaker 5248819171434017143
```
