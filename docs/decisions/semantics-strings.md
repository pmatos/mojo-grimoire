# Current decisions about Strings and printing

This page continues [the static checker](semantics.md#the-static-checker).
The reference is the [pinned compiler](semantics.md#the-reference).
The storage part of #238 covers the String operations in #243 on
programs the language already reads.

## Constructing and writing text

`String()` creates the empty String. With arguments, the constructor
joins the text of the values without a separator. For example,
`String(1, True, 2)` gives `1True2`. A String writes its own text
without quotes and an Error writes its message. Integers and Booleans
use their usual representations. Lists and arrays of writable values
use brackets and comma-space separators at every depth (#41).
A place is borrowed for reading, so the constructor and `print` can
both use a list reached through a `read` parameter or a `ref` binding.
A struct that cannot be written, or a list or array of such structs,
gives `notPrintable` in `print` and `noMatchingInit` in `String`.
The constructor also gives `noMatchingInit` for `None`.

A call of `print` writes its arguments with spaces between them and
ends the line. A function, struct or local named `print` hides the
prelude call (#244). As a value, `print` gives `None`. It can initialize
a variable, be assigned, be returned from a function returning `None`
or supply a literal element. The bare name `None` still supplies no
value (#442, #183). In particular `s == None` still reports the
unresolved name. The pin reports `noMatchingMethod` there (#183).

A quoted literal can supply printed text or a message in `Error` or
`raise`. The [existing exclusion](semantics-subset.md#outside-the-subset)
still applies elsewhere (#180, #238). A String produced by a constructor
or a function is a stored value. A variable named `String` hides the
type at a later annotation and hides the constructor in a call.
A user declaration of the same name takes precedence over the prelude.

## Stored values and calls

A String is implicitly copyable and can be transferred. A copy has
independent contents. A variable declared without an initializer must
receive a value before it is read. An empty String is initialized.
A String occupies 24 bytes with alignment 8. This size is independent
of its text. For example, a list containing three Strings has a
`byte_length()` of 72, whatever its capacity. A String itself supplies
no elements to the list initializer. With `s = String(12)`, the call
`List[String]([s])` gives a list containing `12`. The call
`List[String](s)` gives `noMatchingInit`. A String field also prevents
a struct from conforming to either register-passing trait.

A `ref` bound to a String place or a returned reference aliases the
existing slot. A binding to a computed String, such as `s.copy()`,
`s + s` or a call returning a String by value, instead gives it
independent mutable storage (#124). A conversion `Int(s)` also gets
its own slot. A byte count or predicate gives `escapingReference`
once the call itself resolves.

A String operation takes its receiver first. An expression such as
`String(False).lower().byte_length()` evaluates the calls in order.
A borrowed place is read after evaluating the remaining arguments.
With `s = String(12)` and `change(mut x: String)` appending `9` and
returning `3`, `print(s, change(s), s)` writes `129 3 129`. From the
same initial value, `String(s, change(s), s)` gives `1293129`, while
`s.byte_length()` evaluated before the change gives `2`. A call that
raises stops evaluation at that operand (#974).

In a fieldwise initializer, each String field is copied in source
order among the pending getters and list literals. With initial text
`12` and a getter that appends `9`, `Snapshot(r.text, r[3], r.text)`
therefore captures `12` and `129`. An ordinary call in the same position
runs before either copy. A copy that is the last use of a different
owner can release that owner before the next getter. A later use
retains it until that use. The recordings `field_copies.mojo` and
`field_last_use.mojo` distinguish these orders.

Addition concatenates. In `s += t`, the destination must be mutable
and cannot also supply the borrowed argument. Thus `s += s` gives
`argumentExclusivity` and `s += s.copy()` doubles the text. A direct
assignment of a sum can build it in its left operand, so `s = s + s`
also doubles the text. If the right operand has the destination's
shape, the left must overlap that shape. Compare the places through
the origins of references, including returned references. Distinct
fields have different shapes. For example, `w.left = w.right + w.left`
gives `argumentExclusivity`. Indices into the same list or array have
the same shape, so `w[0] = w[1] + w[0]` passes. An explicit copy has
separate storage. A reference returned with an entire struct as its
origin overlaps its fields, but its shape differs from theirs.

The destination of `+=` is checked after its indices and before its
right operand. With a read-only parameter `s`, `s += missing` gives
`immutablePlace`, as does `xs[0] += missing` through a read-only list.
An unknown name in the index still gives `unknownVariable`. In an
explicit `s.__iadd__(missing)` the argument is typed first, so that
call gives `unknownVariable`.

The right operand of `+=` is read, and its origin is checked against
the destination. The compiler converts it to a `StringSpan`, and does
not check a span converted from a call result whose origin strictly
contains the destination. So it accepts `s.v.t += s.wt()` when `wt`
returns `self.v.t`. The model departs (D-0035, #1628) and gives
`argumentExclusivity`, as the compiler does for `s.v.t += s.v.t`.

## Operations

- Comparisons order the text lexicographically. A String is true
  when it is nonempty. The same truth test applies under `Bool(s)`,
  `not`, `and`, `or` and in conditions.
- `upper()` and `lower()` apply the Unicode case mappings in
  `Core.StringCase`. A mapping can give multiple scalar values.
- `byte_length()` counts UTF-8 bytes. The [String diagnostic
  classes](conformance-classes.md#string-units) distinguish
  `len(s)`, integer indices and contiguous positional slices. A
  [strided read](semantics-slices.md#string-slices) fits no getter.
- `startswith` and `endswith` accept a String and optional start and
  end offsets in bytes. Positions in the text must be code point
  boundaries. The default end, `-1`, means the end of the text.
  Other negative offsets count back from that end. The selected
  interval must contain the entire affix (`Core.StringAffix`).
- `Int(s)` and `s.__int__()` both call the raising decimal conversion
  in `Core.Integer`. A caller must handle the error or be allowed to
  propagate it, even for known numeric text. The message quotes the
  original input and distinguishes overflow.
- `==` and `!=` are overloaded, so an operand of another type gives
  `noMatchingMethod`. Each ordering has a single candidate, so the
  same operand gives `typeMismatch`, as in `s < 1`
  ([classes](conformance-classes.md)).
- A method of a String or a literal named without a call gives
  `unsupportedBoundMethod`, as in `var f = s.upper`, whether or not the
  model runs the method, so `var f = s.find` gives it too. A method that
  the type overloads gives `ambiguousCall`, a reference to an overloaded
  declaration (rule 2 of #1596): `strip`, `lstrip`, `rstrip`, `split`,
  `resize`, `write`, `__init__`, `__eq__` and `__ne__` of a String, and
  `split` and `__init__` of a literal, which declares `strip` and
  `__eq__` once. Each member was probed on the pin
  (`bound*.cases.json` in both string folders).
  `s.__len__` gives `ambiguousStringLength`. As an argument of `print` a
  method named without a call leaves the pack unresolved
  (`typeMismatch`), and in `String(...)` it gives `noMatchingInit`. The
  members that are not methods, such as `digits` or `INLINE_CAPACITY`, are
  constants that the type gives, and `"ab".value` is a value of a type of
  its own (rule 10 of `string-members` and rule 9 of `string-literals`
  in `tests/sweep/`). The private fields, such as `_len_or_data`, stay
  outside the subset, since they depend on where the bytes lie (#1903).
- `replace(old, new)` replaces each non-overlapping occurrence of `old`,
  from the left. The empty text occurs before each character and not
  after the last, so `String("ab").replace("", "-")` gives `-a-b`, and
  empty text stays empty. Both parameters are `StringSpan`s, which a
  String or a literal converts to; anything else is `typeMismatch`,
  since `replace` has one candidate. A literal has no `replace`.
- `sep.join(xs)` writes the elements of one list or array `xs`, as
  `print` writes them, with `sep` between them, and gives a String. Its
  parameter is a `Span` of elements that are `Writable` and `Copyable`:
  a list or array variable of `Int`, `Bool`, String or lists of them, or
  a list literal whose elements have one such type. An empty list
  literal, a mixed one, a list literal of list literals, a `String`, an
  `Int` and a list of a struct that cannot be written are
  `typeMismatch`; no argument or two are `arityMismatch`. The receiver
  is evaluated before the argument.
- `t.format(a, b, …)` writes its arguments into the template `t`
  (`MojoGrimoire.Core.formatTemplate`): `{}` takes the next argument,
  `{n}` the argument at position `n`, read as `Int` reads text, and
  `!r` writes the representation instead, such as `'it\'s'`, `Int(1)`
  or `List[SIMD[DType.int, 1]]([Int(1)])`; `{{` and `}}` are braces. An
  unclosed or stray brace, a missing argument, a name, a conversion
  other than `s` or `r`, and mixing `{}` with `{n}` are errors, the
  first from the left. A String's `format` raises the error, so a caller
  that does not raise gives `raisingCall`. A literal's `format` reports
  it when its function is instantiated (`violatedConstraint`), so only
  a function reachable from `main` is rejected. An argument that cannot
  be written, such as `None`, is `notPrintable`. A struct that writes
  itself is written by its writer, and its representation lists its
  fields; both are outside the subset until the interpreter runs a
  struct's writer here.
- `count(substr)` counts the non-overlapping occurrences of `substr`
  from the left. The empty text occurs once more than the receiver has
  bytes. `count_codepoints()` counts scalar values.
- `isupper()` holds when no character changes on uppercasing and at
  least one changes on lowercasing. `islower()` swaps the two. So a
  titlecase letter such as `ǅ` is neither, and a character that neither
  mapping changes, such as a digit, is ignored. The rule was checked on
  the pin for every scalar value, alone and after `A` or `a`.
  `is_ascii_digit()` holds for nonempty text of ASCII digits.
- `s * n` repeats the text `n` times, and a count below one gives empty
  text. The result is a `String`, also for a literal. A literal's `*` is
  overloaded, so a `Bool` count gives `noMatchingMethod`. A String's is
  not, so it gives `typeMismatch`. `2 * s` gives `noMatchingMethod`. An
  open list literal on the right is an `Int`. A result of more bytes than
  the run's fuel left stops it with `outOfFuel`, as a list's `resize`
  does.
- `ascii_rjust`, `ascii_ljust` and `ascii_center` pad the text to a
  width in bytes, with a space or the first byte of a fill. Text that is
  at least as wide is returned as it is. `ascii_center` puts the smaller
  half of the padding on the left. The fill is a `StaticString`: a value
  of a literal type converts to it, and a `String` does not
  (`typeMismatch`). An empty fill fails as an index out of bounds, but
  only when padding is needed. A fill of more than one byte pads with
  its first byte, though the library documents one byte. Padding with a
  fill whose first byte is not ASCII would give text that is not UTF-8,
  so it stops the run as outside the subset, however the fill is
  written; with no padding needed the fill is unused. Padding of more
  bytes than the fuel left stops the run with `outOfFuel`.

## Quoted literals

A quoted literal, or several adjacent ones, may stand in any expression
(#238). Its type is `StringLiteral["text"]`, which holds its text, so two
literals of different text have different types. The rule, recorded on
the pin in `tests/sweep/string-literals/`, is:

- Stored, a literal becomes a `String` of the same text: in a `var`
  without an annotation, an element of a list or array literal, a `ref`,
  and wherever a `String` is expected, such as a parameter, a field, a
  return value or an assignment, the `String` parameter of an overload
  included, whose convention then breaks no tie between overloads. The elements of a list literal of literals are `String`s,
  also for `len`, `List[String](…)` and a comparison. The one exception
  is an explicit `copy()` of a literal, however copies and sums nest: a
  `var` or a `ref` that it initializes keeps the literal type, so
  `c = "cd"` on `var c = "ab".copy()` gives `typeMismatch`.
  Such a variable binds no `mut String` parameter and has no `+=`
  (`typeMismatch`). A literal is not a place: passed `mut`, it gives
  `immutablePlace`.
- `+` of two literals is the literal of the joined text. With a literal
  on its left, `+`, `*` and the comparisons are overloaded, so a right
  operand that is not text gives `noMatchingMethod`. Only the operator is
  overloaded: a named call such as `"ab".__add__(1)` has one candidate,
  so a misfit gives `typeMismatch` and a wrong number of arguments
  `arityMismatch`. A named `__add__` adds only a literal: a `String`
  argument gives `typeMismatch`. `-` and negation give
  `missingMethod`. `and` and `or` on two text values give a `String`.
- A method that a literal shares with a String gives the same result,
  except that `copy()` gives the literal. A name that the literal type
  lacks, such as `replace` or `__iadd__`, gives `unknownAttribute`,
  even when String has it. Subscripts, slices and `len` give the String
  diagnostics.
- A parenthesized operator expression may be the receiver of a member,
  as in `(s + "a").upper()`. A write into it, a subscript of it and its
  transfer are outside the subset.

Rejected: putting the literal's members that the model lacks inside the
subset as rejections. The literal members that the model has no
operation for yet are `MojoGrimoire.Check.unmodelledLiteralMembers`, and a use of
one is outside the subset, as for String.

## Views of a text

A view of a text, `StringSpan`, refers to the text and holds no copy (#1820). A variable,
a list, a tuple or a field holds one, and its type then names the origin, as that of a
[pointer](semantics-pointers.md) does. So one set of rules says when a change ends a view, a list of views and
a pointer.

- **A list of views is an ordinary list** whose elements are views that name
  what they show. `append`, `insert`, a comprehension and a loop need no rule of their own. A
  function that takes such a list has a hidden parameter for the origin.
- `for w in words` over a list of views gives views of the text. Their origin is that of what the elements show, so a
  change of the list does not end them. `words[i]` names the element, and an
  assignment to it ends that view.
- **A set or a dictionary of views is one of the library's structs** with a parameter for each origin, as a
  function that takes a list of views is. A key of another text is a value of another type, so it does not fit.
- **A conditional expression of two views** has a type that names both texts, so a change of either ends it.

Rejected: a list with a type of its own for each kind of view. It needed a copy of each rule of
lists, and each missing copy was a program that the model rejected.

## Not yet modelled

- A view knows the variable whose text it shows, and not where the bytes lie. So a
  program that changes the bytes below a view, or points into them, waits
  for the design of the storage of a text (#1903).
- Text of bytes that are not UTF-8 stops the run as outside the
  [subset](semantics-subset.md#outside-the-subset).
- The members that the model lacks are `MojoGrimoire.Check.unmodelledStringMembers`, and
  a call of one is outside the subset. A name that String lacks, such as
  `s.nosuch()`, is `unknownAttribute`. `s *= 2` gives `missingMethod`,
  since String has no `__imul__`, once it has required a destination that
  may change; a named call, `s.__imul__(2)`, is `unknownAttribute`. A type operand such as `String * 2`
  gives `typeMismatch`, since the type declares `__mul__`. An
  argument of a member may be given by its name, as in `count(substr="a")`
  ([the parameters](semantics-keyword-arguments.md)).

The recordings under `tests/conformance/strings` and
`tests/conformance/rejected/string_*` exercise these operations.
`MojoGrimoireTest.Parse.StringStorage`, `StringEffects`,
`StringReferences` and `StringFields` also exercise error order,
reference aliases and calls with side effects.
