import VersoManual
import MojoGrimoire.Check.Need
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Need`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What a statement needs: readable blocks" =>

:::moduleDocs
:::

A program with two errors shows only one of them, so it matters which is
met first. A declaration is looked at where something first needs it, and
only as far as that use needs it. In the program below the body of `f` holds
an error, a `Bool` that is 3. Yet the error reported is the unknown type
`Nope`, because calling `g` needs the signature of `g`, and the call comes
first.

```
def f():
    g(1)
    var q: Bool = 3

def g(a: Nope):
    pass
```

Without the call, the error of `q` would be reported.

:::readable MojoGrimoire.Check.Need
*Definition: a need.* A use needs one of four things. A name that is no
variable needs what it declares: all overloads of a function, up to their
signatures, or the traits of a struct. A written type needs the same of the
names in it. A value that is made, copied, transferred or converted needs
what its struct holds: its fields and its initializers. A use of a member
needs that too, and then the member, with all its overloads. No use needs
the body of a function.
:::

:::readable MojoGrimoire.Check.valueTy MojoGrimoire.Check.calledParams
The needs of a use depend on the type of the value it uses, and on the
parameters of what it calls.
:::

:::readable MojoGrimoire.Check.bracketNeeds
*Rule: what type arguments need.* `f[List[S]]()` needs what the struct $`S`
holds, because `List[S]` can be copied only if $`S` can. An array, an optional
value and a tuple are alike. `f[S]()` needs nothing of $`S` but its name.
:::

:::readable MojoGrimoire.Check.namedStruct? MojoGrimoire.Check.operandNeeds MojoGrimoire.Check.plainContainer MojoGrimoire.Check.givenNeeds MojoGrimoire.Check.passedNeeds
*Rule: what values need.* An operator needs its method of the struct on
either side. This holds for the name of a struct as well, so in `A + 1` an
error in what `A` holds comes first, while `_ = A` needs only the traits of `A`. `var t = s` needs what the struct of `s` holds when `s` may be
copied implicitly; when it may not, that is the error. `var t = s^` and
`var t: S = 1` need it as well. A value that a call returns needs nothing
more where it is stored, as in `var t = h()`. An argument needs nothing when
it is only read, or transferred to a parameter of its type. It needs what the
struct holds when a `var` parameter takes a copy, or when it is converted.

A value of another type never becomes a list, an array, a tuple or an optional
value of a struct. So `var t: List[S] = 3` is an error before anything that
`S` holds, while in `var t: List[List[S]] = 3` what `S` holds comes first.
:::

:::readable MojoGrimoire.Check.soughtName MojoGrimoire.Check.failedCall
A call that fits none of the overloads, or more than one, needs them all the
same. It is an error where it stands, so in `f(1, 2) and g(1)`, where `f`
takes one argument, an error in the signature of `g` comes later.
:::

:::readable MojoGrimoire.Check.chosenArg MojoGrimoire.Check.triedNeeds MojoGrimoire.Check.constructors MojoGrimoire.Check.choiceNeeds
*Rule: choosing an overload.* A call of an overloaded function, method or
initializer tries each overload that takes the number of arguments given, in
the order of the text. An argument that is no value of its parameter's type
could be converted by an initializer of that type, so it needs what that
struct holds. The try ends at the first argument that does not fit. So with
`def g(a: Int)` and `def g(a: S)`, the call `g(3)` needs what `S` holds,
although the first one fits.
:::

:::readable MojoGrimoire.Check.methodNeed?
*Rule: the needs of a method as a value.* `S.m` where a value is expected needs the
method `m` of `S`, as a call of it does.
:::

:::readable MojoGrimoire.Check.Expr.needs MojoGrimoire.Check.Expr.argNeeds MojoGrimoire.Check.Place.needs
*Rule: the needs of an expression.* The needs of an expression come in the
order of the text. A call needs the function before its arguments, so in
`g(zz)` an error in the signature of `g` comes before the unknown `zz`. A function as a value is needed as a called one is,
with the types in its brackets. An
operator needs its method after both operands. In `s[i]` the receiver comes
first, then `__getitem__` and then `i`, and `s[i] = v` needs `__setitem__`
right after `__getitem__`. A list or a tuple needs what
its elements' struct holds, whatever the elements are. The length of a list
and its elements by index need it too.
A method that is named without a call is needed as in a call.
:::

:::readable MojoGrimoire.Check.Stmt.needs MojoGrimoire.Check.blockNeeds MojoGrimoire.Check.bodyNeeds
*Rule: the needs of a statement.* A declaration needs the names in its type,
then its value. A value that stands alone as a statement needs what its
struct holds, while `_ = s` and `ref r = s` do not. A condition needs the
`__bool__` of a struct. `var s: S` alone needs only the traits of `S`. The
statements of a body have their needs in the order of the text, those of a
nested block after the condition over it.
:::

:::readable MojoGrimoire.Check.firstStmts
The first statements of a body are counted in the same order, those inside a
statement right after it. The shortest beginning of a body that has an error
ends in the statement that holds it.
:::

:::readable MojoGrimoire.Check.gettersIn
*Definition: getters in a type.* In the signature
`def __getitem__(self, List: B) -> List[1]` the parameter `List` hides the type of that
name, so `List[1]` is a subscript of the parameter, and the type needs the
`__getitem__` of `B`.
:::

```pins

MojoGrimoire.Check.Need 7843021524781155607

MojoGrimoire.Check.valueTy 7053433057242072825

MojoGrimoire.Check.calledParams 14806100167513782190

MojoGrimoire.Check.bracketNeeds 3189107877104749596

MojoGrimoire.Check.operandNeeds 10583902501540402325

MojoGrimoire.Check.givenNeeds 4589706815610618264

MojoGrimoire.Check.passedNeeds 659221633131222713

MojoGrimoire.Check.soughtName 9265087179436972522

MojoGrimoire.Check.Expr.needs 18127786517232777595

MojoGrimoire.Check.Expr.argNeeds 7655575195586310610

MojoGrimoire.Check.Place.needs 17037759042632754161

MojoGrimoire.Check.Stmt.needs 15964279189533466527

MojoGrimoire.Check.blockNeeds 5824310720797838410

MojoGrimoire.Check.bodyNeeds 1291219079938197503

MojoGrimoire.Check.firstStmts 18172056266792784851

MojoGrimoire.Check.failedCall 16312287522934768971

MojoGrimoire.Check.plainContainer 4523699897684865942

MojoGrimoire.Check.chosenArg 13426951560302925454

MojoGrimoire.Check.triedNeeds 5921398395934266880

MojoGrimoire.Check.constructors 9936112458483737546

MojoGrimoire.Check.choiceNeeds 5987528179008018152

MojoGrimoire.Check.namedStruct? 8013782700130406663

MojoGrimoire.Check.methodNeed? 3909131024062325084

MojoGrimoire.Check.gettersIn 15285003819577180641
```
