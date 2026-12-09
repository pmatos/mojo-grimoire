# Current decisions: semantics, comparisons of arrays and lists

This page continues [semantics.md](semantics.md) and
[semantics-operators.md](semantics-operators.md) with what a comparison
means when it compares two arrays, two lists or two `Bool`s, and what
`and`, `or`, `not` and a condition mean on `Int` and list operands.

## Comparisons of arrays and lists

Two arrays of the same type compare with `<`, `<=`, `>`, `>=`, `==` and
`!=` when their element type does, and two lists of the same type with
`==` and `!=`, as the pinned nightly does. The human ruled on 2026-11-20
that the model follows the compiler fully (#166, option a); #185 extends
it to lists. Part 1 of #166 and #185 model the element types `Int`,
`Bool`, and arrays and lists of them (`MojoGrimoire.Check.Compare`):

- The order is lexicographic, element by element, with `False` before
  `True`, and recursive through nested arrays and lists: `[1, 9] < [2, 0]`
  and `[[1]] < [[2]]` are `True`, and two lists are equal when they have
  the same length and equal elements. The methods compare elements with
  their own `__lt__` and `__eq__`; for these types only the result shows.
- Both operands are passed by reference: a named array or list, an
  element or a field is read, not copied, and so is a call that returns a
  reference, also one whose origin is a temporary. A place is read once
  both operands are evaluated, as any operand, so `a == bump(a)` sees what
  `bump` changed. A value whose last use is the comparison is destroyed
  once it is done, as for a `read` argument: a parameter before the
  temporaries the comparison borrows, a local variable after them
  ([semantics-interpreter.md](semantics-interpreter.md), #407). A bare `p^` operand is
  borrowed, not moved (#84): the compiler warns that the transfer has no
  effect, and `p` stays usable, in any expression or condition. On the
  left of `==` it is written `(p^)`, since `p^ == x` is XOR. So
  `while ab^ < [True, True] and t:` runs, and the condition's next run
  finds `ab` there (#272); `print([[1], [2]] == a^)` then `print(a[0])`
  runs too. `p^` must still be a value that the function could transfer:
  initialized, not a `read` or `ref` parameter, nor an element. The same
  holds for a struct's comparison method whose parameter for the operand
  is `read` or `ref`; a `var` one moves it
  ([semantics.md](semantics.md#the-static-checker)).
- A literal compared with an array or a list is converted to the other
  operand's type, element by element, as a call converts its argument
  (part 2 of #166, `literalFits`): an array of `n` elements takes `n`
  that each fit its element type, a list any number, and an `Int`, a
  literal of `Int`s, as `var x: Int = [1]` does. An element that is an
  operator or a call fits by the result of the method it calls, also a
  struct's `__add__`, `__lt__` or `__call__`, and `List[u]()` fits only
  its own type. A literal on the right
  takes the left operand's type. One on the left takes the right
  operand's, unless that is a literal too, or a comparison that does not
  conform, such as an array of lists ordered: then it keeps its own type,
  an array of its first element's type. With `a = [1, 2]` and `xs` a list
  of `Int`s, `a == [[1], [2]]`, `a == [[1], 2]`, `[[1], [2]] == a`,
  `[1, 2] == a`, `[1, 2] == [[1], [2]]`, `[[1]] == [[[1]]]`, `[1] == xs`,
  `[] == xs`, `xs == [1, 2]` and `xs == [[1]]` run. A list has no `<`, so
  a literal compared with it by `<` keeps its own type. The literal on
  the right is checked as the method's argument (`rightParam`), and the
  copies inside its elements' own expressions come before its misfit,
  as a call's arguments' do (#363): `xs == [ys + ys]` is `implicitCopy`,
  the copy inside `ys + ys`. One that
  does not fit is a type mismatch, found before the operands are read:
  `a == [[]]`, `[[1]] == [1]`, `xs == [True]`, `a == [p + p, 2]` with
  `p + p` a struct. A literal on the left that keeps its own type, as it
  does not fit or the comparison converts none, makes the right operand,
  which fits it no better, a type mismatch: `[1, 2, 3] == a`,
  `[True] == xs`, `[ys^] == xs`, and `[[1]] < v` with `v` an array of
  lists. An inner literal of another
  length where an `Int` is expected on the right, `a == [[1, 2], 3]`, fits
  no initializer of `Int` (`noMatchingInit`), but only once `a` is read,
  as in a call: beside an uninitialized `a` it is `uninitializedUse`.
  Otherwise a literal is an array, unless the other operand is an `Int`
  (see [semantics-lists.md](semantics-lists.md#arrays)).
- An operand of another type, an array or a list of another length or
  element type, an `Int`, a `Bool` or, beside an array, a list, is the
  compiler's "cannot be converted", `typeMismatch`. So are an `Int` or a
  `Bool` compared with an array or a list, and `[1] == []`. An integer
  literal compared with either, `1 == a`, fits none of the literal's
  overloads (`noMatchingMethod`).
- An element type that does not conform to `Equatable`, or to
  `Comparable` to order the arrays, is the compiler's "invalid call to
  '__eq__': violated constraint", `violatedConstraint`
  ([conformance-classes.md](conformance-classes.md#violated-constraints)):
  `None` for every operator, and a list to order them. A list has no
  order of its own: `xs < ys` is `missingMethod`.
- The pin's optimized build compares two one-element arrays as equal
  when a struct's `__deinit__` prints, where `-O0` compares the elements.
  The human ruled this a compiler bug on 2026-11-21 (#235,
  [D-0010](../conformance/decision-log.md)); the model compares the
  elements. Two lists in that position compare their elements at every
  optimization level.
- At `-O3`, the default, the pin also compares arrays of arrays of
  one-element arrays wrongly when two comparisons of them are printed
  together: `[[[1]]] > [[[0]]]` is `False` beside `==`, with no destructor
  involved. The human ruled this a compiler bug on 2026-11-21 (#257,
  [D-0013](../conformance/decision-log.md)); the model compares the
  elements, as `-O0` to `-O2` do.
- The checker finds both errors from the operands' types, once they are
  typed and before either is read: a mismatch first, then a constraint.
  So `var a: Array[Int, 1]` compared with `[1, 2]`, or an uninitialized
  list compared with an array, is a mismatch, not a use of an
  uninitialized value.

Two `Bool`s also compare with `<`, `<=`, `>` and `>=`, `False` first, as
`Int`s do (#185). A `Bool` compared with an `Int` is a type mismatch,
and `1 < True` fits none of the literal's overloads. A `Bool` compared
with an empty literal, `t == []` or `True < []`, is the compiler's
"cannot be converted from list literal to 'Bool'", `typeMismatch`,
found before the operands are read, so also beside an uninitialized
`t` (#286), in the type phase (`boolLiteralMisfit`). An empty literal on
the left, `[] == t`, stays `invalidType`, as on the compiler. A `Bool`
compared with a literal whose first element is an `Int`, a list, an
array, a struct or `None`, but no literal, `f >= [List[Int](), 0, []]`,
`t == [x, []]` or `t == [p, []]` with `p` a struct,
is that type mismatch too, found before the literal's elements are
built, so before its empty literal, once their own expressions are
typed: `f >= [ys + ys, []]`, with `ys: List[Int]`, is `implicitCopy`
(`boolRhsMisfit`, #338). A literal that holds an empty literal at any
depth has no type of its own, so a `Bool` compared with one is the same
type mismatch, as `t == [[]]`,
`t == [[], []]`, `t == [[], 1]`, `t == [[[]]]`, `t == [True, []]`,
`t == [f, []]`, `t == [[1], []]` and `t == [[], 1, []]`. One whose first
element is an integer literal and that holds only integer literals and
literals is the compiler's attempt at `Bool`'s initializers instead,
`noMatchingInit`: `t == [1, []]`, `t == [1, 2, []]` and
`t == [1, [1], []]`, where `t == [1, x, []]` and `t == [1, True, []]`
are the mismatch (`boolRhsMisfit`, #300). Both are found before
the literal's elements are built, once their own expressions are typed:
`t == [[], ys + ys]` with `ys: List[Int]` is `implicitCopy`, and a
literal on the left, `[1, []] == t`, keeps `invalidType` where the
compiler gives `noMatchingInit`, waiting for #165. A literal that holds
no empty literal keeps the model's class and waits for #165: the
compiler gives `noMatchingInit` for `t == [1]`, `t == [True]` and
`t == [f, f]`, where the model gives `typeMismatch`.

Part 2 of #166 changed the class of some comparisons that `main`
rejected otherwise. #260 bridged each statement and condition to
`main`'s result until part 4 of #96 typed every function before it
checked its flow, as the compiler does; part 4 removed that bridge (#281).
So `a == [[1, 2]]` with `a = [1]` is `noMatchingInit`, `[1] < xs` is
`typeMismatch`, and `[w[0][0]] == w[0]`, with `w: Array[List[Int], 1]`,
is `invalidatedReference`: the subscript `w[0]` invalidates the element
that the literal reads late (#282,
[semantics-references.md](semantics-references.md#references)), as the
compiler says.

A literal that holds a place whose value is not implicitly copyable is
ordered by its conversion to the other operand's type (#338). On the
left, beside a right operand that is no literal, one that fits is
converted, and its copy comes as its elements are built:
`[y, [x]] != rl`, with `y: List[Int]` and `rl: List[List[Int]]`, is
`implicitCopy`, as the compiler says. One that is not converted, or does
not fit, or that is compared with another literal, is built on its own
first, so that `[y] > al` and `[y] == t` are `implicitCopy` before the
misfit (`heldLeft`). Either way the operands' own expressions are typed
first, so that `[y] == -t` is `missingMethod`. On the right, beside a left operand that holds no
such place, one that does not fit is a type mismatch before its
elements are built: `rl == [y, [t]]` and `[[1]] >= [y]` are
`typeMismatch`. So is a literal on the right that does not fit a left
operand of a scalar type: its places are copied after the misfit
(#363), so `x == [[y]]` and `t == [[y]]` are `typeMismatch`, as the
compiler says.

Not yet modelled. Each stays rejected, with a class that is still not
the compiler's; where #185 changed the class, the bullet says so:

- The rest of the comparisons with a literal that holds a place whose
  value is not implicitly copyable keep every check they had before
  #166 (`keepsBefore`), and wait for #338: a literal on the right that
  fits an array whose comparison does not conform, `al < [y, [x]]`,
  is `implicitCopy` where the compiler reports `violatedConstraint`
  first, and one on the left compared with an `Int`, `[y, y] == x`,
  whose conversion waits for #165 and #170, keeps its class too. So
  does a comparison with `List[u]()`, which is no literal
  the compiler converts: `List[Int]() < a` is `missingMethod`, as it
  says, but beside such a literal the compiler converts the literal to
  its type, so `[y, [x]] == List[List[Int]]()` is `typeMismatch` where it
  reports `implicitCopy`, and `List[List[Int]]() == [y, [t]]` is
  `implicitCopy` where it reports `typeMismatch`.
- A literal on the left that holds an inner literal of another length
  where an `Int` is expected, `[[1, 2], 3] == a`. The compiler converts
  it, fails SIMD's constraint (`noMatchingInit`) in a later pass than its
  reads, and reports an uninitialized read in either operand first. That
  order is #338's; until then the literal is not converted and keeps the
  checks it had before #166: the right operand is copied, so a named one
  is `implicitCopy`, and an uninitialized read is `uninitializedUse`, as
  the compiler says.
- A literal on the left with no type of its own that does not fit the
  right operand, or that the comparison does not convert, `[[]] == a`,
  `[[]] < v` or `[] == []`, which the compiler cannot type ("cannot emit an empty list without a contextual type", a message
  no pattern classifies); the model keeps its result, `invalidType`.
- An element type that holds a struct. The compiler requires the
  struct's conformance to `Equatable` or `Comparable`, not the methods it
  declares, and calls the struct's `__eq__` and `__lt__` element by
  element. Conformances come with #194; part 3 of #166 follows it, for
  arrays and lists. A list of structs compared with an empty literal,
  `List[P]() == []` or `!= []`, went from `invalidType` to
  `typeMismatch` with #185, since the literal now takes the list's type;
  the compiler gives `violatedConstraint` for a struct without the
  conformance.
- A list of `None`, `List[NoneType]`, and `xs == None`, which need `None`
  as a type and an expression (#183). `xs == None` and `xs != None` went
  from `implicitCopy` to `unknownVariable` with #185, since `xs` is now
  read uncopied and the model has no `None` expression; the compiler
  gives `typeMismatch`.
- An inner literal that initializes a `Bool`, `bs == [[True]]`,
  `a == [[True]]` or `[[True]] == a`, with `a` an array of `Bool`s,
  where the compiler finds no initializer (`noMatchingInit`, #165). `literalFits` leaves its fit
  unknown, so the comparison keeps the checks it had before part 2: a
  type mismatch beside a list on the left, and `implicitCopy` of a named
  array, or of a list on the right. A `Bool` operand compared with a
  literal, `t == [1]` or `bs[-1] >= [[3]]`, and a literal passed to a
  struct's `__eq__` that takes a `Bool`, are `noMatchingInit` for the
  compiler too, and `typeMismatch` in the model (#165), also
  `bs[-1] >= [[3]]`, whose negative index the flow phase finds after it
  (#96).

## The comparison methods by name

An array has the six comparison methods `__lt__`, `__le__`, `__gt__`,
`__ge__`, `__eq__` and `__ne__`, and a list `__eq__` and `__ne__`, which
they may call by name: `a.__lt__(b)` is `a < b`, with the operator's
meaning and misfits (#236). The receiver and the operand are passed by
reference, as these methods take them `read`: a named array, a field, an
element or a call that returns a reference is read, not copied, and the
receiver is read once the operand is evaluated, as an operator's operand
is, so `a.__eq__([bump(a)])` sees what `bump` changed. A bare `p^` operand
is borrowed (#84), also as the receiver, `p^.__lt__(b)`, which the
parser reads as the place `p`.

- A literal operand is converted to the receiver's type, element by
  element, as the operator's right operand is: `a.__eq__([1, 2])` and
  `a.__lt__([[0], [9]])` run. One that does not fit, another array of
  another length or element type, and an `Int`, a `Bool` or a list, are
  `typeMismatch`, found from the types before either is read, as an
  empty literal beside an array of another size is too.
- An element type that does not conform, `None` for the six and a list to
  order them, is `violatedConstraint` of the receiver's type and the
  method, found before the operand is read: two arrays of `None` compare
  not at all, so `var a = [f()]` compared with another is that error, and
  so is an array of lists ordered. A mismatched operand comes first, as it
  does for the operators.
- A list has no order: `xs.__lt__(ys)` is `unknownAttribute` of `List`,
  as the compiler reports that the value has no such attribute.
- A method call with another number of arguments, `a.__lt__()` or
  `a.__lt__(a, a)`, is `arityMismatch`, once the arguments' own
  expressions are typed. A method that the type lacks,
  `a.__cmp__(b)`, is `unknownAttribute`.
- A receiver that is no place, such as a literal `[1].__lt__([2])`, a
  call's result or `List[Int]()` compared by `__eq__`, is outside the
  subset (#206): the parser rejects the member of a value that is not a
  place, and the compiler's own report of the temporary's mutability is
  not modelled.

Not yet modelled. An array or a list whose element type holds a struct has
no such method yet (#194): the call is `unknownAttribute` where the
compiler accepts it, as the operators keep their earlier result. An
`Int`'s or a `Bool`'s comparison methods by name, such as
`x.__lt__(y)`, are not modelled either; the compiler accepts them, as it
does the operators. Both wait for a ticket of their own.

## Tests of `Int` and list operands

`and`, `or`, `not` and the condition of an `if` or a loop test an `Int`
or a list with its `__bool__`, as the pinned nightly does (#187; #179
for `not 1`, and the `Int` and list rows of #195): an `Int` is true when
it is not zero, and a list when it is not empty
(`MojoGrimoire.Interp.truthOf`).

- `and` and `or` on two operands of the same type, two `Int`s or two
  lists, give the operand that decides, of that type, as on two structs
  of the same type (#191): `2 and 0` is `0`, `0 or 5` is `5`, and
  `x and 3`, with `x` an `Int`, is an `Int`. A place that decides is
  copied, so two lists there, `xs and ys` or `mk() or xs`, are
  `implicitCopy`, while two temporaries or two transfers run. On
  operands of different types, an `Int` beside a `Bool`, a list, or a
  struct that declares `__bool__`, each is converted to a `Bool`, and so
  is the result: `x and b` is a `Bool`, so `var r: Int = x and b` is
  `typeMismatch` and `(x and b) + 1` is `missingMethod`.
- Inference marks the test of an `Int` or a list beside an operand of
  another type, and that of a condition, as `truth`, the model's
  `e.__bool__()` (`MojoGrimoire.Parse.toBool`, `inferCond`). `not` and
  `truth` read a place by reference, uncopied, and a bare `p^` there is
  the place `transferred p`, which the compiler borrows: `not xs^`,
  `if xs^:` and `xs^ and x` leave `xs` usable. A struct operand's `p^`
  still moves (#84).
- The right operand runs only when the left one does not decide. A
  temporary list on the left dies once it is tested, before the right
  operand runs, unless it decides; the temporary of `not`, of `truth` and
  of a condition dies once it is tested, before the body runs. A place
  whose last use is the test dies then too.
- The compiler folds a constant test, such as `True`, `1`, `not 0` or
  `1 < 2`, and code that it makes dead is no use of the values it names,
  which then die earlier than the model destroys them (#346). The model
  has run such `Bool` programs since before #187. In a program that holds
  a constant test that makes code dead (an `if` or a loop with a constant
  condition, or `and` or `or` whose constant left operand decides beside
  a right operand that is no constant, in any function or method), the
  model rejects every test of an `Int` or a list as `typeMismatch`:
  `not`, a condition, and `and` or `or`. Before #187 such a test was
  `typeMismatch` too, or `implicitCopy` where it copied a list place. The
  model does so in a last check, once the program is otherwise accepted
  (`MojoGrimoire.Check.checkFolded`, which takes the bodies in the order
  of the type phase), so a program that the compiler rejects for another
  error gets that error. So `1 or f(a)`, `if 0:` and
  `if False: print(not n)` stay rejected, and `1 or 2` runs.
- An integer literal expression, one made only of literals, arithmetic
  and negation, keeps its exact value. A comparison of two of
  them is exact, and `not`, `and`, `or` and a condition test the exact
  value: `not (4611686018427387904 * 4)` is `False`. It wraps to 64 bits
  only when it becomes an `Int`, at a `var`, an argument, a `return`, a
  printed value, a list element, a struct field, an index or a range
  argument, or beside an `Int` operand (#433). A literal expression that
  makes a constant test also works out code the compiler makes dead,
  which the previous bullet covers (#346).
- A struct condition is its `__bool__` call, as on `and` (#361); one
  whose type declares none is as before (#195). An empty literal beside
  a list, `xs and []`, which the compiler cannot type ("cannot emit an
  empty list without a contextual type"), stays `invalidType` (#128). `not s` on a struct
  whose `__bool__` returns no `Bool` stays `typeMismatch`, where the
  compiler inverts the result with its `__invert__` (#420).
