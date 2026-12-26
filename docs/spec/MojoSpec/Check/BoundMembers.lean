import VersoManual
import MojoGrimoire.Check.BoundMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of a value named without a call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.methodsNamed MojoGrimoire.Check.givenMethod MojoGrimoire.Check.boundMethod?
*Definition: the methods of a value.* The rule for a method named without a call holds
for the types of the library, for literals of text, for views, for ranges and for the
structs of the program, where a method declared several times is overloaded, and `__init__` always is.
So it does for a method that a struct or a type parameter has without declaring it, such as the
`copy` of one that can be copied and the `write_to` of one that can be written.
:::

:::readable MojoGrimoire.Check.fixedMember MojoGrimoire.Check.memberTy
*Rule: the type of a member.* A part of a value is a field and has the type of the
field. The part `_len` of a list is an `Int`. A method has no type, and `copy` named on a value that
cannot be copied is `notCopyable`. An assignment to a
method, a constant or a type is `immutablePlace`, plain or augmented:

```
var x = 1
x.MAX = 2      # immutablePlace
x.clamp += 1   # immutablePlace
```
:::

```pins
MojoGrimoire.Check.methodsNamed 15544853801873759458

MojoGrimoire.Check.givenMethod 12687740226825311937

MojoGrimoire.Check.boundMethod? 15378700241180221820

MojoGrimoire.Check.fixedMember 15424467500742480905

MojoGrimoire.Check.memberTy 8623141557983901181
```
