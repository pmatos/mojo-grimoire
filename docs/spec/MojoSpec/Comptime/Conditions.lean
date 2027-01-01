import VersoManual
import MojoGrimoire.Comptime.Conditions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Traits and methods with a condition: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.told MojoGrimoire.Comptime.withParents MojoGrimoire.Comptime.conditionsOf MojoGrimoire.Comptime.whereOf
*Definition: the condition of a conformance.* `struct B[X](K where c)` conforms
to `K` when `c` holds, and `not K` is `K where False`. The condition is written
with the parameters by their plain names. That of a trait is also the condition
of the traits that it inherits, but for those that the head names itself. A type
that has a trait has what it inherits too.
:::

:::readable MojoGrimoire.Comptime.denied MojoGrimoire.Comptime.withTraits MojoGrimoire.Comptime.givenBy MojoGrimoire.Comptime.givenDefaults MojoGrimoire.Comptime.conditioned MojoGrimoire.Comptime.installedKey MojoGrimoire.Comptime.instanceDecl?
*Rule: a struct has what its conditions give it.* For each set of values of its
parameters, `B[…]` is the struct written out for them. It has the traits whose
condition is true, with the default methods of these beside its own methods with
other parameters, and the methods whose `where` is not false:
```
@fieldwise_init
struct Box[X: Movable & Deinitable](Copyable where conforms_to(X, Copyable)):
    var value: Self.X

    def show(self) where conforms_to(Self.X, Writable):
        print(self.value)

def main():
    var a = Box(3)
    var b = a.copy()
    b.show()
```

A method with a condition may stand beside a default method of a trait with the same parameters. The struct is
then `traitConformance` for its trait, unless the trait has the condition too. Where the condition of the method does
not hold, a call runs the default, so the call is no error of its own.

A method whose `where` is false is not there. The others of its name keep what they declare, such as their default values.

A `Box` of a type that cannot be copied has no `copy`, and using one there is
`violatedConstraint`. Where a condition is neither true nor false for all values
of the parameters, the use is `unprovenConstraint`, unless a claim that is known
there proves it. A struct whose condition for `Movable` or `Deinitable` is false
cannot be moved or destroyed.
:::

:::readable MojoGrimoire.Comptime.askedAbout MojoGrimoire.Comptime.noteAsked
*Definition: the types that a condition asks about.* `conforms_to(T, K)` needs all that the
struct `T` holds, and not only its traits. In `a and b` the types of `b` count only
when `a` holds, and in `a or b` only when it does not.
:::

```pins
MojoGrimoire.Comptime.told 16026472085924337637

MojoGrimoire.Comptime.withParents 18279000798316286290

MojoGrimoire.Comptime.conditionsOf 635390337596702966

MojoGrimoire.Comptime.whereOf 403976056066465140

MojoGrimoire.Comptime.denied 7578387002256996994

MojoGrimoire.Comptime.withTraits 4618913693220398973

MojoGrimoire.Comptime.givenBy 6300952499370926549

MojoGrimoire.Comptime.conditioned 11801546896727792575

MojoGrimoire.Comptime.instanceDecl? 9575198153034217256

MojoGrimoire.Comptime.askedAbout 12382134661709625052

MojoGrimoire.Comptime.noteAsked 8522992377243449883

MojoGrimoire.Comptime.givenDefaults 6472566801132442929

MojoGrimoire.Comptime.installedKey 7573839222075951553

```
