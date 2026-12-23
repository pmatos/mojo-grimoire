import VersoManual
import MojoGrimoire.Core.Syntax
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Syntax`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Places, expressions and statements: readable blocks" =>

:::moduleDocs
:::

The places, expressions and statements of the core calculus.

A place names a location that holds a value: a variable, the location returned
by a call, a field of a place, or an element of a list or an array, whose index is an expression.
Mojo's `p^.f` and `p^.m(…)` read a field of, or call a method on, the place
`p` reached by a transfer, which borrows `p` instead of moving it: the
place `transferred p`. So is a bare `p^` where it is borrowed, such as
an operand of a comparison that takes it by `read` or `ref`, or what a
function that returns a reference returns. Places are their own syntactic category because Mojo's argument
conventions pass some arguments as locations and others as values: a place
used as an argument is passed as a reference when the parameter's convention
is `read`, `mut` or `ref`, and read as a value otherwise.

Mojo destroys each value as soon as possible, right after its last use.
The core calculus makes destruction explicit with the statement `drop`, and
with `dropIfPresent` when a slot may have no value on that path, and
with the expression `withDrops` for a value whose last use is inside an
expression. No Mojo program contains them: the chapter on the
destruction of values makes them explicit, so that running a program
never has to find a value's last use. That chapter also gives
each temporary that a returned reference may point into a hidden variable,
which `temp` fills (`tempName`).

:::readable MojoGrimoire.Core.Place MojoGrimoire.Core.Expr
*Definition: places and expressions.* A place $`p` names a location that holds a value:

```grammar MojoGrimoire.Core.Place
p
var    x
deref  e
field  p.f
index  p[e]
transferred  p\,\hat{}
```

A call $`e` that returns a reference denotes the location it returns.
Each occurrence has a distinct identity. $`x` is a variable, $`p.f` the field $`f` of the value in $`p`, and
$`p[e]` the element at index $`e` of the list or array in $`p`. The place
$`p\,\hat{}`, which the Lean calls `transferred`, is Mojo's `p^` followed
by a field or a method, as in `p^.f` or `p^.m()`, or a bare `p^` where it
is borrowed, such as an operand of a comparison that takes it by
`read` or `ref`, the argument of `List[u](p^)`, the value of `_ = p^`
or the target of `ref r = p^`. The place $`p` is borrowed. Mojo forbids
changing it directly through `p^`, though a method whose `self` is
`var` consumes it and a reference bound to it retains its mutability.
Places and expressions are defined together, since a call and an index
are expressions.
An expression $`e` is one of:

```grammar MojoGrimoire.Core.Expr
e
int,bool,str  n \mid b \mid s
num           n_t

place         p
transfer      p\,\hat{}
copy          p.\mathsf{copy}()
call          f(e^*)
method        p.m(e^*)
unary         \mathit{unop}~e
binary        e~\mathit{binop}~e
list          [e^*]_t
listInit      \mathsf{List}[t](e^+)
withDrops     \mathsf{drops}(e; p^*; p^*; p^*)
temp          \mathsf{temp}~x := e
funRef        f
callValue     e(e^*)_t
```

Here $`n` is an integer literal, $`b` a boolean and $`s` a string literal.
An integer literal is exact and has no type until one is expected of it.
$`n_t` is the constant $`n` of the number type $`t`, which a literal becomes
then, or by a conversion such as $`\mathsf{Int8}(5)`.

* $`p` uses a place. Read as a value, it copies the value implicitly, which
  only an implicitly copyable value allows. Passed as an argument to a
  $`\mathsf{read}`, $`\mathsf{mut}` or $`\mathsf{ref}` parameter, it passes
  the location itself.
* $`p\,\hat{}` transfers the value out of $`p`, which is uninitialized
  afterwards. The Lean calls it `transfer`.
* $`p.\mathsf{copy}()` makes an explicit copy of a copyable value.
* $`f(e^*)` calls the function $`f`, or constructs the struct $`f` when $`f`
  names a struct, as Mojo's `S(args)` does.
* $`p.m(e^*)` calls the method $`m` on the value in $`p`.
* $`[e^*]_t` builds a value of the type $`t`, a list or an array, with the
  elements $`e^*`: Mojo's literal `[e1, e2]`, or `List[u]()` when it is
  empty. Mojo gives `[e1, e2]` the type `Array[u, 2]` unless a list is
  expected where it stands. A literal as written has the type $`?`,
  which inference replaces only when a list or an array is expected, or
  with $`\mathsf{Int}` for a literal `[e]` of one `Int` made of literals
  and operators where an `Int` is expected, which is the value of $`e`.
* $`\mathsf{List}[t](e^+)` is Mojo's `List[u](e1, e2)` with at least one
  argument. With one, a list or an array of $`t`, it is a new list of
  copies of its elements; with more it is invalid: no initializer of
  `List` takes its elements as arguments. The Lean
  calls it `listInit`.
* $`\mathsf{drops}(e; p^*; q^*; r^*)` performs the operation $`e`,
  destroying the values in the places $`p^*` once its operands are read,
  those in $`q^*` once it is done, before the temporaries that a call
  borrows are destroyed, and those in $`r^*` after them: the parameters
  go in $`q^*` and the local variables in $`r^*`. No program contains
  it: the destruction of values adds it where a value's last use is
  inside an expression.
* $`\mathsf{temp}~x := e` is a temporary origin argument of a call that
  returns a reference: it moves the value of $`e` into the hidden
  variable $`x`, which a declaration with no value made blank, and is the
  place $`x`. So the temporary lives as long as a local variable would:
  until the last use of the reference that points into it. No
  program contains it either: the destruction of values adds it.
* $`f`, written where a value is expected with no call, is the function
  $`f` of the program used as a value, of its function type. It is no
  place: a function lives in no location.
* $`e(e^*)_t` calls the value of the expression $`e`, of the function
  type $`t`, with the arguments $`e^*`, which it passes as $`t` says. Any
  call whose callee is not the name of a function, such as `g(1)` for a
  variable `g`, `xs[0](1)` or `pick()(1)`, is one.
:::

:::readable MojoGrimoire.Core.LoopExit MojoGrimoire.Core.LoopExit.keyword
*Definition: loop exits.* A loop exit is $`\mathsf{break}`, which leaves
the innermost loop, or $`\mathsf{continue}`, which goes on to its next
test.
:::

:::readable MojoGrimoire.Core.Stmt
*Definition: statements.* A statement $`s` is one of the following, where a
block $`s^*` is a sequence of statements:

```grammar MojoGrimoire.Core.Stmt
s
pass       \mathsf{pass}
decl       \mathsf{var}~x : t~(= e)^?
refDecl    \mathsf{ref}~x = e
assign     p = e
expr       e
discard    \_ = e
print      \mathsf{print}(e^*)
ifElse     \mathsf{if}~e : s^*~\mathsf{else} : s^*
whileLoop  \mathsf{while}~e : s^*
ret        \mathsf{return}~e^?
loopExit   \mathsf{break} \mid \mathsf{continue}
drop       \mathsf{drop}~p
dropIfPresent  \mathsf{dropIfPresent}~p
```

An $`\mathsf{if}` with no $`\mathsf{else}` has an empty else block. The Lean
calls the declaration `decl`, the loop `whileLoop`, the return `ret`, and
$`\mathsf{break}` and $`\mathsf{continue}` the loop exit `loopExit`.
$`\mathsf{ref}~x = e` binds $`x` to the location that $`e` names, a place
or a call that returns a reference, so that $`x` is another name for it.
$`\_ = e`, also written $`\mathsf{var}~\_ = e`, evaluates $`e` and
discards it, and declares nothing: a place, or a call that returns a
reference, is only located, neither copied nor moved, and any other value
is destroyed after the values that its operation last uses.

Only the destruction of values adds the two drop statements. $`\mathsf{drop}~p`
takes the value out of $`p` and destroys it. An empty place makes this
operation stuck. $`\mathsf{dropIfPresent}~p` first tests whether $`p`
holds a value. For example, on leaving a loop, a slot initialized in
the body can still be empty if the loop ran zero times.
:::

:::readable MojoGrimoire.Core.tempName MojoGrimoire.Core.isTempName
*Definition: hidden variables.* The $`k`th temporary of a function body
that the destruction of values names gets the hidden variable $`\%k`
(`Expr.temp`). No name of a program holds `%`, so no hidden variable is
a variable of the program, and a name that starts with `%` is one.
:::

:::readable MojoGrimoire.Core.movedOf MojoGrimoire.Core.Expr.movedVar? MojoGrimoire.Core.movedVar?_movedOf MojoGrimoire.Core.takenReceiver MojoGrimoire.Core.Place.heldIn MojoGrimoire.Core.Expr.takenReceiver? MojoGrimoire.Core.Expr.asTransfer
*Definition: a move at a last use.* The value of a variable $`x` that
dies as it is read, `movedOf x`, is $`x` moved out: the destination takes
the value of $`x`, as it takes that of the transfer `x^`, and no copy is
made. Only the destruction of values writes it, where a copy into a
destination that owns it would be the last use of $`x`. A call $`x.m(\ldots)`
whose `self` is a `var` parameter takes the value of $`x` in the same way,
written `x^` at the head of the places that die once its operands are read.
So does a call on the whole value of another call, held in the temporary
$`x` (`Place.heldIn`).
:::

:::readable MojoGrimoire.Core.unmadeOf MojoGrimoire.Core.unreadOf MojoGrimoire.Core.Expr.unmade? MojoGrimoire.Core.Stmt.unmade?
*Definition: a copy that is not made.* A declaration or an assignment that
copies a value into a variable that dies at once is written `unmadeOf y e`.
What $`e` reads to find the value still runs, and the variable $`y` is left
with no value. So is a `return` whose value no caller reads, since a cleanup
on its way always leaves another way.

*Definition: a result that is not read.* A declaration whose call gives its
result to a variable that dies at once is written `unreadOf y e`. The call
runs as a statement of its own, which destroys its result as it ends, and
$`y` is left with no value.
:::

:::readable MojoGrimoire.Core.resultName
The value of a `return` waits in a hidden variable, `$result`, while the
cleanups on its way out of the function run.
:::

:::readable MojoGrimoire.Core.dyingAfter MojoGrimoire.Core.Expr.dyingAfter?
*Definition: a copy that ends its source.* `dyingAfter e ds`, an operand of
an operation, is a copy made in its turn of the place $`e`, or of what the
reference that the call $`e` returns points to, right after which the places
`ds` die. Only the destruction of values writes it.
:::

:::readable MojoGrimoire.Core.forHeader MojoGrimoire.Core.rangeMore MojoGrimoire.Core.rangeNext
*The cursor of a range loop.* A `for` header carries an iterable.
The loop saves a private copy of that range, tests for another
element and, if there is one, takes it. The cursor and its operations
have names that cannot occur in a program.
:::

:::readable MojoGrimoire.Core.LoopBinding MojoGrimoire.Core.LoopBinding.header MojoGrimoire.Core.loopBinding? MojoGrimoire.Core.LoopBinding.keyword MojoGrimoire.Core.LoopBinding.bind
*Definition: how a loop binds its elements.* A `for` binds each element
by its name alone, as a variable of its own (`for var`) or as a reference
(`for ref`), and its header says which. A name bound alone to the next
value of a range or of a list the loop owns may not change; `for var` and
`for ref` declare it first and then assign the value, so that it may.
:::

:::readable MojoGrimoire.Core.tempsIn MojoGrimoire.Core.rootTemps MojoGrimoire.Core.tempsList
*Definition: the temporaries of an expression.* These are the hidden
variables that the `temp` expressions in an expression name, in the order
evaluation fills them, those inside a temporary's value first.
A call that supplies a place contributes its borrowed temporaries before
the remaining arguments. Each index manages its own temporaries.
A skipped operand creates none. A `while` loop keeps the temporaries of its
condition out of the slots live at its head: each run of the condition
makes them and destroys them again. Those made in a call's arguments that
die at the call die with its temporaries, the last made first.
:::

:::readable MojoGrimoire.Core.methodCallee MojoGrimoire.Core.dotParts MojoGrimoire.Core.calleeMethod MojoGrimoire.Core.setterCallee MojoGrimoire.Core.reflectedCallee MojoGrimoire.Core.operandTurns MojoGrimoire.Core.inPlaceOperator MojoGrimoire.Core.inPlaceCallee MojoGrimoire.Core.boolTest
*Definition: method callees.* A call may name the method $`m` of the
struct $`S` as a function, $`S.m`, which takes the receiver as its first
argument, as Mojo's $`S.m(r, \ldots)` does: inference makes such a call of
an operator or a call whose operand is a struct that declares the
method, and of a method call written through the struct's name,
$`S.m(r, \ldots)`. A reflected callee $`{\sim}S.m` swaps the
method's first two parameters: a reflected operator, such as $`a + b`
that calls $`b.\mathtt{\_\_radd\_\_}(a)`, evaluates its operands left to
right and right and passes the right one as the receiver (`reflectedCallee`). Its
operands have turns, as those of a call whose arguments are given by keyword
do (`operandTurns`). No name of a program
holds `.` or `~`, so no such callee names a function or a struct. A dot inside the
brackets of a type, as in `SIMD[DType.int8, 4]`, separates nothing. The
setter callee is the one that $`q[i] = e` calls. The
in-place callees, such as those of `__iadd__` and `__ilshift__`, are those
that $`p \mathrel{+}= e`, $`p \mathrel{<<}= e` and the other in-place
operators call. A call of $`S.\mathtt{\_\_bool\_\_}` with one operand is the test
of a struct operand that inference makes for `and`, `or` and `not`. A
test under the releases that the destruction of values puts around it is
the same test, and `not` of a test whose `__bool__` does not give a
$`\mathsf{Bool}` inverts what it gives (`UnOp.invert`).
:::

:::readable MojoGrimoire.Core.Place.refCalls MojoGrimoire.Core.Expr.refCalls MojoGrimoire.Core.refCallsIn MojoGrimoire.Core.Stmt.refCalls
*Definition: origins of call results.* Each statement has its own list
of calls used as places. The operands of a call precede the call itself,
so their origins are available when determining its own. Nested blocks
have their own lists. Listing a call does not evaluate it.
:::

```pins
MojoGrimoire.Core.unreadOf 15363150987015618820

MojoGrimoire.Core.Place.heldIn 15813650761545884037

MojoGrimoire.Core.Place 3049627717320149117

MojoGrimoire.Core.Expr 16997033209503428269

MojoGrimoire.Core.Stmt 6024465665840456387

MojoGrimoire.Core.tempName 12027615180748258119

MojoGrimoire.Core.isTempName 2238392724899210486

MojoGrimoire.Core.tempsIn 5603544769907274333

MojoGrimoire.Core.tempsList 12468348240173800942

MojoGrimoire.Core.methodCallee 16943423859498266162

MojoGrimoire.Core.calleeMethod 7494290936530381237

MojoGrimoire.Core.inPlaceCallee 8964843172228481350

MojoGrimoire.Core.boolTest 1877369061317266151

MojoGrimoire.Core.LoopExit 16051971981709104493

MojoGrimoire.Core.LoopExit.keyword 14084475138145968892

MojoGrimoire.Core.forHeader 3822790827266465733

MojoGrimoire.Core.rangeMore 5508938332731540573

MojoGrimoire.Core.rangeNext 13477128332558440295

MojoGrimoire.Core.Place.refCalls 4385408214747546823

MojoGrimoire.Core.Expr.refCalls 13627828040614175790

MojoGrimoire.Core.refCallsIn 15596610118247619146

MojoGrimoire.Core.Stmt.refCalls 16973743379636357744

MojoGrimoire.Core.rootTemps 13947122692679895703

MojoGrimoire.Core.setterCallee 12877042547002268821

MojoGrimoire.Core.reflectedCallee 15181925190670606095

MojoGrimoire.Core.movedOf 11073819981294418232

MojoGrimoire.Core.Expr.movedVar? 253905761558441845

MojoGrimoire.Core.movedVar?_movedOf 5952774366163250559

MojoGrimoire.Core.Expr.asTransfer 12797566160073403228

MojoGrimoire.Core.LoopBinding 6996456948178585849

MojoGrimoire.Core.LoopBinding.header 5107493949683539563

MojoGrimoire.Core.loopBinding? 4208460115066449722

MojoGrimoire.Core.LoopBinding.keyword 1353674779386939106

MojoGrimoire.Core.LoopBinding.bind 2694361579532358079

MojoGrimoire.Core.inPlaceOperator 189283520860108739

MojoGrimoire.Core.unmadeOf 3331402479040854487

MojoGrimoire.Core.Expr.unmade? 3387164226220976371

MojoGrimoire.Core.Stmt.unmade? 8122224204665548306

MojoGrimoire.Core.dyingAfter 13671543161485451750

MojoGrimoire.Core.Expr.dyingAfter? 7780444565312237995

MojoGrimoire.Core.takenReceiver 4057806250010892197

MojoGrimoire.Core.Expr.takenReceiver? 3126912508144245168

MojoGrimoire.Core.operandTurns 16966069897498059438

MojoGrimoire.Core.resultName 12468819188964678822

MojoGrimoire.Core.dotParts 5535232579397512784
```
