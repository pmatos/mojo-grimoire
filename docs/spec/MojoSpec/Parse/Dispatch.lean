import VersoManual
import MojoGrimoire.Parse.Dispatch
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Dispatch`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Methods of operators on structs: readable blocks" =>

:::moduleDocs (fingerprint := "15027571793923272744")
:::

Which method of a struct an operator or a call calls, as
inference decides it (#191). An operator or a call on a struct value
calls the method that the struct declares itself, with the operand read
by reference, as the pinned nightly 1.3.0.dev2026111905 does. Inference
makes it a call of the method as a function, `S.m(r, …)`
(`MojoGrimoire.Core.methodCallee`), which the checker, elaboration and
the interpreter treat as any other call.

A binary operator `a op b` calls the method of `a`'s struct that `op`
names, such as `__add__` or `__lt__`, when `b` fits its parameter.
Otherwise it calls the reflected method of `b`'s struct, such as
`__radd__` for `+`, or `__gt__` for `<`, when `a` fits its parameter, so
also when `a` is an `Int`, a `Bool`, a list or an array, or a struct that
lacks the method, of any type, its own too; `==` and `!=` reflect to
themselves. When neither fits,
the method of `a`'s struct is called, and the checker reports its misfit.
A method that the compiler looks up and that takes another number of
operands than its operator is called as one that fits, so that its
misfit is the error where the compiler reports it (#231).
A method fits only when its receiver and its other operand can be passed
with their conventions: a `mut` parameter, `self` among them, takes only
what may change, a place or a returned reference (`TyEnv.mutableAt`);
with no such method, the operator stays as it is, and the checker
reports the method that `a`'s type lacks, or the misfit of its built-in
operator. `!=` never falls back to `__eq__`, nor `>` to `__lt__` of the
left operand, and the methods that a trait supplies by default are not
modelled (#194).

`-a` calls `__neg__`, and `not a` negates what `__bool__` gives. `a and b`
and `a or b` convert each struct operand with `__bool__`, and each `Int`
or list operand with `truth` (#187), unless both operands have the same
type: then the operator gives the operand that decides, as the checker
and the interpreter say. `p += e`, `p -= e` and
`p *= e` call `__iadd__`, `__isub__` and `__imul__` of `p`'s struct,
with no fallback to `__add__`. A subscript `p[i]` read as a value calls
`__getitem__`, and assigned calls `__setitem__` when the struct declares
both. A call `f(…)` of a variable `f` whose struct declares `__call__`
calls it: the variable hides a function, `len`, `range`, `print` or a
struct of its name. So does a call `p.f(…)` of a field `f` whose struct
declares `__call__`, when the receiver's struct has no method `f` (#196).

:::readable MojoGrimoire.Parse.callOfCallable (fingerprint := "5133732423339043889")
*Definition: a call of `__call__`.* The `__call__` method of a struct,
called on a place: the method's call with the place first, as `self`,
then the other arguments, and the method's result as its type.
:::

:::readable MojoGrimoire.Parse.declaredMethod MojoGrimoire.Parse.inPlaceMethod MojoGrimoire.Parse.otherParam (fingerprint := "11709485608895280507")
*Definition: the methods an operator may call.* A struct type declares a
method by its name. The reflected method of a binary operator, called on
its right operand, is `MojoGrimoire.Check.reflectedMethod`. The in-place
method of $`p \mathrel{\mathit{op}{=}} e` is `__iadd__`, `__isub__` or
`__imul__`. The parameter that takes a binary operator's other operand is
the one after `self`, of a method that takes exactly one.
:::

:::readable MojoGrimoire.Parse.TyEnv MojoGrimoire.Parse.TyEnv.lookup MojoGrimoire.Parse.TyEnv.push MojoGrimoire.Parse.TyEnv.freePlace MojoGrimoire.Parse.TyEnv.placeTy (fingerprint := "14064061350418250532")
*Definition: the types in scope.* Inference keeps the types of the
variables in scope, innermost first, and the variables that may not
change: `read` and `ref` parameters, and `ref` bindings that may not
change what they point to. A place may change when its variable may and
it is no transfer. An operator's result has its `binaryResult`.
:::

:::readable MojoGrimoire.Parse.TyEnv.mutableAt MojoGrimoire.Parse.TyEnv.mutableArgs MojoGrimoire.Parse.TyEnv.canPass (fingerprint := "9065735280227397370")
*Definition: what may change.* An operand may change when it is a place
that may, or a call or a method call that returns a reference whose
origins are all parameters it may change: `mut` ones, `self` among them,
or `ref` ones passed what may change. Only what may change is passed to a
`mut` parameter, which decides which method of an operator is viable
(#191). A subscript of a struct with a setter is let through, for the
checker to reject, since its write-back is not yet modelled (#198).
:::

:::readable MojoGrimoire.Parse.chooseBinary (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit) (fingerprint := "12780980431753675402")
*Rule: the method of a binary operator.* $`a \mathbin{\mathit{op}} b`
calls the method of $`a`'s struct that $`\mathit{op}` names when $`b`
fits its parameter, else the reflected method of $`b`'s struct when $`a`
fits its parameter, whatever $`a`'s type, its own included, else the
method of $`a`'s struct, whose misfit the checker reports; with no
method of $`a`'s struct and no reflected method that fits, the operator
stays as it is (#191). A method fits only when its receiver and its
other operand can be passed with their conventions: a `mut` parameter,
`self` among them, takes only a place that may change, as in the
compiler, so a temporary or a read-only operand moves the choice on.
A method that the compiler looks up, the forward one, and the reflected
one when the forward one does not fit, is called when it takes another
number of operands than its operator (`operatorMisfit`): the compiler
rejects it as it resolves its signature, after typing the operands, and
the call's misfit of its arguments is that error (#231).
:::

:::readable MojoGrimoire.Parse.borrowedTransfer (fingerprint := "10469368262331001772")
*Definition: a borrowed transfer.* A transfer $`p\,\hat{}` that the
compiler checks as a transfer but borrows becomes the place
$`p\,\hat{}`: the one argument of $`\mathsf{List}[u](p\,\hat{})`
(#103), the value of $`\_ = p\,\hat{}` (#250), an operand of a
comparison that borrows it (`borrowedOperand`, #84), and an
$`\mathsf{Int}` or a list that $`\mathsf{not}`, a mixed $`\mathsf{and}`
or $`\mathsf{or}`, or a condition tests (#187). Any other expression
stays as it is.
:::

:::readable MojoGrimoire.Parse.toBool (fingerprint := "16354005452214137451")
*Definition: converting to a Bool.* An operand of $`\mathsf{not}`,
$`\mathsf{and}` or $`\mathsf{or}` whose struct declares `__bool__` is the
call of it. An $`\mathsf{Int}` or a list is its test
$`\mathsf{truth}\ e`, which borrows a bare $`p\,\hat{}` (#187).
:::
