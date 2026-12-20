import VersoManual
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.Compared
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Dispatch`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Methods of operators on structs: readable blocks" =>

:::moduleDocs
:::

Which method of a struct an operator or a call calls, as
inference decides it. An operator or a call on a struct value calls
the method that the struct declares itself, with the operand read by
reference. Inference makes it a call of the method as a function,
`S.m(r, …)` (`MojoGrimoire.Core.methodCallee`), which validation, the
destruction of values and execution treat as any other call.

A binary operator `a op b` calls the method of `a`'s struct that `op`
names, such as `__add__` or `__lt__`, when `b` fits its parameter.
Otherwise it calls the reflected method of `b`'s struct, such as
`__radd__` for `+`, or `__gt__` for `<`, when `a` fits its parameter, so
also when `a` is an `Int`, a `Bool`, a String, a list, an array or a struct that
lacks the method, of any type, its own too; `==` and `!=` reflect to
themselves. When neither fits,
the method of `a`'s struct is called, and validation reports its misfit.
A method that is looked up and that takes another number of operands
than its operator is called as one that fits, so that its misfit is the
error where Mojo reports it.
A method fits only when its receiver and its other operand can be passed
with their conventions: a `mut` parameter, `self` among them, takes only
a mutable place or a mutable returned reference (`TyEnv.mutableAt`).
When a declared method cannot be used, String addition and comparisons
borrow their operands. Other operators keep their built-in form.
Validation reports any missing method or ill-typed operand. `!=` never falls back to `__eq__`, nor `>` to `__lt__` of the
left operand. Comparison traits supply methods before lookup.

`-a` calls `__neg__`, and `not a` negates what `__bool__` gives. `a and b`
and `a or b` convert each struct operand with `__bool__`, and each `Int`,
String or list operand with `truth`. With two operands of the same
tested type, the operator instead gives the operand that decides.
`p += e`, `p -= e` and
`p *= e` call `__iadd__`, `__isub__` and `__imul__` of `p`'s struct,
with no fallback to `__add__`. A subscript `p[i]` read as a value calls
`__getitem__`, and assigned calls `__setitem__` when the struct declares
both. A call `f(…)` of a variable `f` whose struct declares `__call__`
calls that method. The variable hides a function or struct of the
same name, including a prelude name such as `len`, `range`, `print` or
`String`. So does a call `p.f(…)` of a field `f` whose struct
declares `__call__`, when the receiver's struct has no method `f`.

:::readable MojoGrimoire.Parse.callOfCallable
*Definition: a call of `__call__`.* The `__call__` method of a struct,
called on a place: the method's call with the place first, as `self`,
then the other arguments, and the method's result as its type.
:::

:::readable MojoGrimoire.Parse.declaredMethod MojoGrimoire.Parse.inPlaceMethod MojoGrimoire.Parse.otherParam
*Definition: the methods an operator may call.* A struct type declares a
method by its name. The reflected method of a binary operator, called on
its right operand, is `MojoGrimoire.Check.reflectedMethod`. The in-place
method of $`p \mathrel{\mathit{op}{=}} e` is `__iadd__`, `__isub__` or
`__imul__`. The parameter that takes a binary operator's other operand is
the single operand after `self`. The `out` result does not count
when choosing between a forward and a reflected operator, including
an overload that competes with a comparison default. A getter's
index still comes from a pair of declared parameters.
:::

:::readable MojoGrimoire.Parse.TyEnv MojoGrimoire.Parse.TyEnv.lookup MojoGrimoire.Parse.TyEnv.push MojoGrimoire.Parse.TyEnv.counter MojoGrimoire.Parse.TyEnv.indexResult MojoGrimoire.Parse.TyEnv.placeTy MojoGrimoire.Parse.TyEnv.intElemPlace MojoGrimoire.Parse.genericIndexArg MojoGrimoire.Parse.TyEnv.indexInfo (pin := MojoGrimoire.Parse.TyEnv.rangeResult) (pin := MojoGrimoire.Check.subscriptType)
*Definition: the types in scope.* Inference keeps the types of the
variables in scope, innermost first, and the variables that may not
change. These include `read` and `ref` parameters, immutable `ref`
bindings and the counters of enclosing range loops. A counter
permits a mutable reference bound directly to it. The discard pattern
`_` introduces no counter into scope. Inference distinguishes a local `ref` binding from
a parameter for the resolution of a collection name in a type.
A subscript has the type of the receiver's elements. In a call to
a range's `__getitem__` or an array's `unsafe_get`, an index is
inferred without an expected type. A range constructor
called with the wrong number of arguments supplies no result type.
This fact follows its uses, including subscripts, when identifying
excluded constructs. A call of the prelude `String` gives a String
regardless of its argument count.
An operator's result has its `binaryResult`. A place
is the element of an `Int` when its outermost index is into one, which a
subscript of a list is not. It keeps, too, the structs that the
program's declarations resolve in their order (`resolvedInOrder`).
:::

:::readable MojoGrimoire.Parse.TyEnv.freePlace MojoGrimoire.Parse.TyEnv.mutableAt MojoGrimoire.Parse.TyEnv.mutableArgs MojoGrimoire.Parse.TyEnv.canPass
*Definition: what may change.* A place reached without a transfer may change when its variable may.
For a returned reference, this depends on the mutability of its origins.
An operand may change when it is a place
that may, or a call or a method call that returns a reference whose
origins are all parameters it may change: `mut` ones, `self` among them,
or `ref` ones passed what may change. Only what may change is passed to a
`mut` parameter, which decides which method of an operator is viable.
A subscript of a struct with a setter is let through, for validation to
reject, since its write-back is not yet specified.
:::

:::readable MojoGrimoire.Parse.chooseBinary (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit)
*Rule: the method of a binary operator.* $`a \mathbin{\mathit{op}} b`
calls the method of $`a`'s struct that $`\mathit{op}` names when $`b`
fits its parameter, else the reflected method of $`b`'s struct when $`a`
fits its parameter, whatever $`a`'s type, its own included, else the
method of $`a`'s struct, whose misfit validation reports; with no
method of $`a`'s struct and no reflected method that fits, the operator
stays as it is. A comparison default and a differently shaped source
method compete before each direction is tested. When the forward
method is ambiguous, a unique reflected match wins. A reflected overload
with no candidate reports `noMatchingMethod` if there is no forward
method. The two inputs exclude an `out` result, even if it is written
first. A function operand may fit through the same conversions as a
function argument. A method fits only when its receiver and its other
operand can be passed with their conventions: a `mut` parameter, `self`
among them, takes only a place that may change, so a temporary or a
read-only operand moves the choice on. A method that is looked up, the
forward one, and the reflected one when the forward one does not fit, is
called when its signature fails to resolve (`methodResolution`), from the
structs that the declarations resolve in their order, such as
one that takes another number of operands than its operator
(`operatorMisfit`): an error found after the operands are typed, and the
call's misfit of its arguments is that error.
:::

:::readable MojoGrimoire.Parse.borrowedTransfer
*Definition: a borrowed transfer.* A transfer $`p\,\hat{}` that is
checked as a transfer but borrowed becomes the place $`p\,\hat{}`: the
one argument of $`\mathsf{List}[u](p\,\hat{})`, the target of
`ref r = p^`, the value of
$`\_ = p\,\hat{}`, an operand of a comparison that borrows it
(`borrowedOperand`), a built-in `String`, `print` or `len` argument,
the left operand of a mixed `and` or `or`, and an $`\mathsf{Int}`, a String or a list that
$`\mathsf{not}`, a mixed $`\mathsf{and}` or $`\mathsf{or}`, or a
condition tests. Any other expression
stays as it is.
:::

:::readable MojoGrimoire.Parse.borrowedSource
*Definition: the argument of a list's initializer.* The one argument of
$`p.\mathsf{\_\_init\_\_}(e)` on a list $`p` is a borrowed transfer, as
the argument of $`\mathsf{List}[u](e)` is. The arguments of any other call
are unchanged.
:::

:::readable MojoGrimoire.Parse.toBool
*Definition: converting to a Bool.* An operand of $`\mathsf{not}`,
$`\mathsf{and}` or $`\mathsf{or}` whose struct declares `__bool__` is the
call of it. An $`\mathsf{Int}`, a String, a list or a function value is its test
$`\mathsf{truth}\ e`, which borrows a bare $`p\,\hat{}`; a function
value has no `__bool__`, so validation rejects that test.
:::

:::readable MojoGrimoire.Parse.borrowedOperand
*Definition: a borrowed operand.* Given a comparison operator and whether
the comparison takes an operand by `read` or `ref`, a bare transfer
$`p\,\hat{}` there becomes the place $`p\,\hat{}` (`borrowedTransfer`),
which Mojo borrows: it warns that the transfer has no effect, and $`p` stays usable.
Any other operand, and any operand of another operator, is unchanged, so
a transfer passed to a `var` parameter still moves the value.
:::

:::readable MojoGrimoire.Parse.seqTy
*Definition: an array or a list type.* A type is one whose comparisons
take their operands by `read` when it is an array's or a list's.
:::

:::readable MojoGrimoire.Parse.unsignedResult
*Definition: expected types of arguments.* The arguments of a call or a
method call are expected to have the types of the parameters of its
signature, for the number of arguments of the call, and those of a call
with no signature nothing. So `append` takes an element of its list,
`pop()` nothing and `pop(i)` an $`\mathsf{Int}`, and a struct that cannot
be built takes nothing. A call with no signature has the type of a
struct the program declares, the prelude `String` constructor's `String`,
the built-in `Error` of a message or handler, `len`'s $`\mathsf{Int}`, `print`'s
$`\mathsf{None}`, or none.
:::

:::readable MojoGrimoire.Parse.borrowedIterator MojoGrimoire.Parse.iteratorOrigin MojoGrimoire.Parse.ForLoop MojoGrimoire.Parse.TyEnv.listLoop MojoGrimoire.Parse.TyEnv.forLoop
*Traversal.* The source is evaluated in the enclosing scope.
A range supplies its own cursor. A list place or a reference to a list
supplies a borrowed iterator. A transfer or a fresh list supplies an
owned traversal.
Each borrowed traversal starts with its own cursor over the length.
It binds a read-only reference at each position, in order from the
chosen end. A change to the element through the list is visible through
that reference. A consuming traversal instead takes the first remaining
element into a fresh slot. Its remaining elements live until the last
use of the traversal. An empty list skips the body. Advancing precedes
the body, so that `continue` reaches the next element.
`for var` binds instead a variable of its own: a copy of a borrowed
element, or the element or the range's value itself. `for ref` binds a
reference to the element at the cursor's position of a borrowed list,
which may change where the list may, or a range's value as a variable.
:::

```pins
MojoGrimoire.Parse.borrowedIterator 17604741691737566946

MojoGrimoire.Parse.TyEnv.forLoop 17009289194437741144

MojoGrimoire.Parse.TyEnv.listLoop 13175619678353372836

MojoGrimoire.Parse.ForLoop 4846245756239085431

MojoGrimoire.Parse.iteratorOrigin 7897910002342180097

MojoGrimoire.Parse.TyEnv.rangeResult 15613520639727838386

MojoGrimoire.Parse.callOfCallable 5133732423339043889

MojoGrimoire.Parse.declaredMethod 17857859736496484983

MojoGrimoire.Parse.inPlaceMethod 8417528278957770631

MojoGrimoire.Parse.otherParam 18242401186287125925

MojoGrimoire.Parse.TyEnv 3402386710105467626

MojoGrimoire.Parse.TyEnv.lookup 14144854929894854736

MojoGrimoire.Parse.TyEnv.push 12408593705291347068

MojoGrimoire.Parse.TyEnv.freePlace 4999974923280166166

MojoGrimoire.Parse.TyEnv.placeTy 291641973154535562

MojoGrimoire.Parse.TyEnv.intElemPlace 7827798371898882473

MojoGrimoire.Parse.TyEnv.mutableAt 17184621908442757505

MojoGrimoire.Parse.TyEnv.mutableArgs 12385302099919902913

MojoGrimoire.Parse.TyEnv.canPass 13317343803704573756

MojoGrimoire.Parse.chooseBinary 8502822333000006616

MojoGrimoire.Check.operatorArity 11012524014875023961

MojoGrimoire.Check.operatorMisfit 4719928097737715246

MojoGrimoire.Parse.borrowedTransfer 2173478918816833998

MojoGrimoire.Parse.toBool 1280537551317931538

MojoGrimoire.Parse.borrowedOperand 15592028213812557815

MojoGrimoire.Parse.seqTy 6622428236513104942

MojoGrimoire.Parse.unsignedResult 12045875649350821552

MojoGrimoire.Parse.borrowedSource 9709780713391748732

MojoGrimoire.Parse.TyEnv.counter 14453369594498289799

MojoGrimoire.Parse.TyEnv.indexResult 17136901017830781625

MojoGrimoire.Check.subscriptType 1505037312739417016

MojoGrimoire.Parse.genericIndexArg 13740909591431573889

MojoGrimoire.Parse.TyEnv.indexInfo 16357417819368912908
```
