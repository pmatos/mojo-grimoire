import VersoManual
import MojoGrimoire.Parse.SubsetTyped
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements outside the subset by their types" =>

:::moduleDocs
:::

A statement is walked after the declarations before it, whose types its own
expressions need.

:::readable MojoGrimoire.Parse.TypedScope.assigned
*Assigning to a method.* In the target of an assignment to the
initializer or destructor of a list, or to a method of a range,
the receiver alone is examined for constructs outside the subset.
The assignment gives `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.outsideOperatorWrite MojoGrimoire.Parse.inOperatorResult MojoGrimoire.Parse.writeOutside MojoGrimoire.Parse.Stmt.ownTypedOutside (pin := MojoGrimoire.Parse.TyEnv.rangeAnnotation)
*Definition: in a statement.* A statement's own
expressions are walked, the target of an assignment included, but not
the blocks it holds. A target is
walked as `assigned` says. A write, augmented or not, to a field or an
element of an operator's result lies outside the subset
(`inOperatorResult`), and so does a transfer of the value of an operator or a
literal (`TyEnv.wholeOperand`).
A declaration can lie outside it for the pointers that its variable holds.
:::

:::readable MojoGrimoire.Parse.invalidRangeResult MojoGrimoire.Parse.TypedExclusion MojoGrimoire.Parse.foundTyped MojoGrimoire.Parse.Stmt.typedOutside MojoGrimoire.Parse.Stmt.blockTypedOutside (pin := MojoGrimoire.Parse.TyEnv.rangeResult) (pin := MojoGrimoire.Parse.TyEnv.methodResult) (pin := MojoGrimoire.Parse.TyEnv.iterationType) (pin := MojoGrimoire.Parse.TyEnv.indexResult) (pin := MojoGrimoire.Parse.TyEnv.rangeRead) (pin := MojoGrimoire.Parse.inferExpr)
*Definition: in a block.* The statements are walked in the order of the
file, each before the statements it holds, and numbered as for the other
constructs. Each is inferred with the types in scope before it, which it
may extend. The condition of an `if` or a `while` is inferred as a
condition. A name of a pattern has the type of the part that it stands for. In a `for`, the iterable must give a list, an array, a list iterator, a
range or a dictionary, whole or a part of it, stored or given by an
expression. Its type is inferred before the counter
enters scope with the iterable's element type. The header and its declaration
share a source line. An excluded header comes before other constructs
in the iterable or body. A call used as a receiver is examined at
its position in the statement.
A range constructor, iterator function or method called with the
wrong number of arguments supplies no receiver for an excluded member.
Its own error remains, even through an alias, a copy, a subscript
or an iterator call with further arguments. A subscript on a range
named `List` or `Array` that has the form of a collection type also
keeps its own error. In `for i in List[Int]():`, the index fails before the call
or the loop. An ordinary value subscript gives the range's element
type here. In `for i in List[True]:`, the header is therefore
excluded before checking the Boolean index.
:::

:::readable MojoGrimoire.Parse.subjectName MojoGrimoire.Parse.TyEnv.withParts MojoGrimoire.Parse.TyEnv.matching MojoGrimoire.Parse.TyEnv.namedPart?
*Definition: the names of a pattern.* Where the parts of a subject are looked
for by their types alone, the subject stands under a name of its own, and each
name of the pattern has the type of its part, or of the slice that it stands
for after a `*`.
:::

:::readable MojoGrimoire.Parse.TypedScope.loopOutside MojoGrimoire.Parse.TypedScope.iterableOutside MojoGrimoire.Parse.TypedScope.clausesOutside MojoGrimoire.Parse.TypedScope.withoutComps MojoGrimoire.Parse.Stmt.compsOutside MojoGrimoire.Parse.TypedScope.headOutside MojoGrimoire.Parse.foundWithin
*Definition: in a comprehension.* A comprehension is walked before the statement
that holds it, as the loops and tests that it abbreviates: the iterable of
each `for` with what it may bind, each condition, and then the element, or
the key and the value. In the rest of the statement it is a value of its type, and so is a
list that a loop makes of an iterable. A loop over a struct of the program
is outside the subset where `TyEnv.ownWalkable` says so, and `enumerate`, `zip`,
`map` and `filter` of such a struct are too when it conforms to `Iterable`.
:::

:::readable MojoGrimoire.Parse.outsideGathered MojoGrimoire.Parse.TypedScope.gathered MojoGrimoire.Parse.TypedScope.elementsOutside
*Excluded comprehensions.* A comprehension whose elements are views must take them all from one
place. A set or a dictionary of views, a list of lists of views, and a comprehension that takes
its views from several texts are outside the subset.
:::

:::readable MojoGrimoire.Parse.packLoops MojoGrimoire.Parse.packLoop MojoGrimoire.Parse.FunDecl.packsAsLists MojoGrimoire.Parse.Declared.typedOutside MojoGrimoire.Parse.typedOutsideSubset
*Definition: in a program.* Each function, method, initializer and
destructor is walked as inference reads it, with its builtin type names
bound, the types a variable hides marked, `Self` resolved, and each
shadowing variable under its own name. The methods that traits give and
comparison defaults are available when inferring calls, and so are the copies of
the functions with `*xs`. In the body of such a function `xs` is read as a list, also in a loop over it or
over another name of it. The walk starts from the parameters and reports the first construct at the line of its statement. A
`type_of` outside the subset in a signature is reported at the first statement.
:::

:::readable MojoGrimoire.Parse.TypedScope.ownPattern
*Definition: in a tuple with a view, taken apart.* Such a tuple is walked as the variables of its elements,
which is how inference reads it.
:::

```pins
MojoGrimoire.Parse.TypedScope.assigned 4550671270242800289

MojoGrimoire.Parse.outsideOperatorWrite 17770143067287400276

MojoGrimoire.Parse.inOperatorResult 667119427043502957

MojoGrimoire.Parse.writeOutside 14460647956212590308

MojoGrimoire.Parse.Stmt.ownTypedOutside 3455536955329254066

MojoGrimoire.Parse.TyEnv.rangeAnnotation 409479243432182676

MojoGrimoire.Parse.invalidRangeResult 13062504684357692077

MojoGrimoire.Parse.TypedExclusion 15640661830058350060

MojoGrimoire.Parse.foundTyped 9995989003573775852

MojoGrimoire.Parse.Stmt.typedOutside 5856907419283722033


MojoGrimoire.Parse.Stmt.blockTypedOutside 15026205346436750836

MojoGrimoire.Parse.TyEnv.iterationType 6584004963328358353

MojoGrimoire.Parse.TyEnv.rangeResult 12736215561547910763

MojoGrimoire.Parse.TyEnv.methodResult 5696797831793574887

MojoGrimoire.Parse.typedOutsideSubset 10863949480503288355

MojoGrimoire.Parse.Declared.typedOutside 5997058217375040513

MojoGrimoire.Parse.TyEnv.indexResult 11534152169394748331

MojoGrimoire.Parse.TyEnv.rangeRead 17425948607662589289

MojoGrimoire.Parse.inferExpr 575792163600843821

MojoGrimoire.Parse.TypedScope.loopOutside 4007370212155813225

MojoGrimoire.Parse.TypedScope.iterableOutside 3310556652519620808

MojoGrimoire.Parse.TypedScope.clausesOutside 14986739107377276361

MojoGrimoire.Parse.TypedScope.withoutComps 15151651413569288012

MojoGrimoire.Parse.Stmt.compsOutside 16026953878207032855

MojoGrimoire.Parse.TypedScope.headOutside 17496672018160483698

MojoGrimoire.Parse.foundWithin 11191943657032156935

MojoGrimoire.Parse.packLoops 4088078272559139423

MojoGrimoire.Parse.packLoop 13096924490744138812

MojoGrimoire.Parse.FunDecl.packsAsLists 13634459205667591365

MojoGrimoire.Parse.subjectName 15724417657150038628

MojoGrimoire.Parse.TyEnv.withParts 13963332403226547126

MojoGrimoire.Parse.TyEnv.matching 5196173549887697390

MojoGrimoire.Parse.TyEnv.namedPart? 435933257422151744

MojoGrimoire.Parse.outsideGathered 9024063253426254347

MojoGrimoire.Parse.TypedScope.gathered 7847890096394566593

MojoGrimoire.Parse.TypedScope.elementsOutside 6663143480518778547

MojoGrimoire.Parse.TypedScope.ownPattern 1442690406918291552
```
