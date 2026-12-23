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

:::readable MojoGrimoire.Check.operandNeeds MojoGrimoire.Check.givenNeeds MojoGrimoire.Check.passedNeeds
*Rule: what values need.* An operator needs its method of the struct on
either side. `var t = s` needs what the struct of `s` holds when `s` may be
copied implicitly; when it may not, that is the error. `var t = s^` and
`var t: S = 1` need it as well. A value that a call returns needs nothing
more where it is stored, as in `var t = h()`. An argument needs nothing when
it is only read, or transferred to a parameter of its type. It needs what the
struct holds when a `var` parameter takes a copy, or when it is converted.
:::

:::readable MojoGrimoire.Check.soughtName
A call that fits none of the overloads, or more than one, needs them all the
same.
:::

:::readable MojoGrimoire.Check.Expr.needs MojoGrimoire.Check.Expr.argNeeds MojoGrimoire.Check.Place.needs
*Rule: the needs of an expression.* The needs of an expression come in the
order of the text. A call needs the function before its arguments, so in
`g(zz)` an error in the signature of `g` comes before the unknown `zz`. An
operator needs its method after both operands. A list or a tuple needs what
its elements' struct holds, whatever the elements are. The length of a list
and its elements by index need it too.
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

```pins

MojoGrimoire.Check.Need 2172523382145298734

MojoGrimoire.Check.valueTy 9975848473869208491

MojoGrimoire.Check.calledParams 11168574649434443353

MojoGrimoire.Check.operandNeeds 1104375289438507683

MojoGrimoire.Check.givenNeeds 5017813632160508488

MojoGrimoire.Check.passedNeeds 18030563248802421250

MojoGrimoire.Check.soughtName 3535187903088708600

MojoGrimoire.Check.Expr.needs 16213992224066774703

MojoGrimoire.Check.Expr.argNeeds 8465403044021801064

MojoGrimoire.Check.Place.needs 12336549112896720778

MojoGrimoire.Check.Stmt.needs 13942273276852614785

MojoGrimoire.Check.blockNeeds 14473113466094714752

MojoGrimoire.Check.bodyNeeds 2996060766377113198

MojoGrimoire.Check.firstStmts 15795835113440645830
```
