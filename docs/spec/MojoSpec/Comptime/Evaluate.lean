import VersoManual
import MojoGrimoire.Comptime.Evaluate
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Computing a value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Stmt.valueDecl MojoGrimoire.Comptime.Stmt.blockValueDecl MojoGrimoire.Comptime.withLaterDefaults MojoGrimoire.Comptime.inferWhere MojoGrimoire.Comptime.typeWhere MojoGrimoire.Comptime.readType MojoGrimoire.Comptime.writtenTy
*Definition: the type of a constant.* The type of `e` in `comptime N = e` is
the one that a variable declared `var N = e` in the same place has, and that of a view is
the view's own. It depends on the signatures of the other declarations, not on their bodies, and on
the extensions that the place sees. Those that come later in the file count as well, with what they
say of the number of their arguments (`withLaterDefaults`).
:::

:::readable MojoGrimoire.Comptime.isMadeInit MojoGrimoire.Comptime.isAddedInit MojoGrimoire.Comptime.countedKey
*Convention: initializers that no source declares.* An initializer with values for its parameters in
brackets is one of its own, and so is the one that makes a constant from the values of its fields. The number
of the last initializer that the source declares then grows, with the key of its default values.
:::

:::readable MojoGrimoire.Comptime.Stmt.unflushed MojoGrimoire.Comptime.Stmt.blockUnflushed
*Rule: `flush` at compile time.* A `print` with `flush=True` is `failedEvaluation` when
compile-time code runs it.
:::

:::readable MojoGrimoire.Comptime.evalFuel MojoGrimoire.Comptime.withoutHeld MojoGrimoire.Comptime.finiteRoots MojoGrimoire.Comptime.neverComputed MojoGrimoire.Comptime.namedConstant MojoGrimoire.Comptime.closuresInMemory MojoGrimoire.Comptime.evaluate
*Rule: evaluation.* The value of `e` at compile time is the value that a
function `def value() -> T: return e` of the program returns, by the rules of
the chapter on execution. What it prints is lost. A change that a closure makes to what it holds
lasts to its next call, whatever the closure holds. A run that raises, that
indexes out of bounds, that crashes (`crashReport`), that shifts by a count outside
the width of the type, that divides an integer by zero with `/`, that takes the square root of a number
that is negative, infinite or NaN, that reaches an operation on indices without a result, `keep` or `black_box`, that encodes a byte with `b64encode`, that reads or writes several lanes with a function such as `masked_load`, or that fails in any other
way is `failedEvaluation`. A function with a `ref` parameter is no value that such a function could return. As a constant it
stays the function that the expression names, and the type expected chooses one of several of a name.
:::

:::readable MojoGrimoire.Comptime.reachedNames MojoGrimoire.Comptime.familyOf MojoGrimoire.Comptime.structLeads MojoGrimoire.Comptime.ledTo MojoGrimoire.Comptime.neededBy
*Note: what a value needs.* A value depends only on the functions and structs
that its expression leads to: those that it names, those that their bodies and
signatures name, and so on, and on what a `print` to a file calls. The rest of the program has no influence on it, so
`evaluate` leaves the rest out. When that smaller program is wrong, the error
is the one of the whole program.
:::

:::readable MojoGrimoire.Comptime.calledFunction? MojoGrimoire.Comptime.elementValues MojoGrimoire.Comptime.reifyAll MojoGrimoire.Comptime.withStaticOrigins MojoGrimoire.Comptime.reify MojoGrimoire.Comptime.typed
*Definition: a value as an expression.* A computed value stands in the
program as an expression that gives it: a literal for a number, a `Bool` or a
string, and a literal of its type for a list, an array, a tuple, an optional
value or an `Atomic`. A vector, a static tuple or a variant stands as a call of its type
(`builtFrom?`). A dictionary and a set are made again from what they hold
(`wholeValue`), and an `Error` from its text. A function stands as its name.
A value of a struct of the program stands as its fields. No initializer and no copy
runs to make it, but its destructor runs when it dies.
A struct with origins can be such a value when all of them are static, and keeps them.
:::

```pins
MojoGrimoire.Comptime.isMadeInit 15987479498309897805

MojoGrimoire.Comptime.isAddedInit 11110247702474598522

MojoGrimoire.Comptime.countedKey 8834107671585819588

MojoGrimoire.Comptime.readType 16332512804547600544

MojoGrimoire.Comptime.Stmt.valueDecl 9756054434365813429

MojoGrimoire.Comptime.Stmt.blockValueDecl 6034563001818044966

MojoGrimoire.Comptime.typeWhere 6657733817147348671

MojoGrimoire.Comptime.writtenTy 10018157434924208408

MojoGrimoire.Comptime.evalFuel 9052106973408985181

MojoGrimoire.Comptime.evaluate 9740067744037274724

MojoGrimoire.Comptime.withoutHeld 13551454311665495271

MojoGrimoire.Comptime.elementValues 3808267197474360565

MojoGrimoire.Comptime.reifyAll 9802743069756503353

MojoGrimoire.Comptime.reify 8321784526491030350

MojoGrimoire.Comptime.typed 8584177659825172468

MojoGrimoire.Comptime.reachedNames 12949512953772305586

MojoGrimoire.Comptime.familyOf 17262150597868768000

MojoGrimoire.Comptime.structLeads 16270339036872272401

MojoGrimoire.Comptime.ledTo 17010758269713207215

MojoGrimoire.Comptime.neededBy 11661126122260996337

MojoGrimoire.Comptime.withLaterDefaults 1899379510810819020

MojoGrimoire.Comptime.inferWhere 3172598510687003191

MojoGrimoire.Comptime.neverComputed 17937502503402941527

MojoGrimoire.Comptime.Stmt.unflushed 8402889055551549867

MojoGrimoire.Comptime.Stmt.blockUnflushed 17490493985908115271

MojoGrimoire.Comptime.calledFunction? 14340088236750525751

MojoGrimoire.Comptime.namedConstant 2445856277393380206

MojoGrimoire.Comptime.finiteRoots 7257100085569139555

MojoGrimoire.Comptime.withStaticOrigins 638594100911808367

MojoGrimoire.Comptime.closuresInMemory 4336391254592409813
```
