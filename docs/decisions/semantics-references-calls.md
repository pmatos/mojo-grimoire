# Current decisions: fields of calls that return references

This page continues [semantics-references.md](semantics-references.md) with
`f(p).a`, `f(p)[0]` and `f(p).m()` (#83). The compiler reads each as a
field, element or method of the location the reference names.

## What holds

- The parser binds the call with `ref` right before the statement, and
  reads from that binding (`MojoGrimoire.Parse.bindCall`). The checker,
  elaboration and the interpreter see an ordinary `ref` variable. The call
  runs where its operand stood, the location is read late (#76), and
  mutability, exclusivity, invalidation and temporaries are those of a
  `ref` binding. For an assignment it runs before the index and the value,
  as on the pin. The core calculus and the pinned statements do not change.
- The binding is made only when it cannot reorder effects. The parser
  rejects a call that follows a call, an operator, a transfer or a
  subscript in its statement, one in the right operand of `and` or `or`,
  and one in a `while` condition. Each is a syntax error, exit 3, as
  before #83. So the rule is conservative: it rejects some programs that
  hoisting would keep, such as one after a list's subscript, because the
  parser does not know the types. In particular, a list reads an index
  before the value in `a[i] = change(i, p).a`, while a custom setter can
  read it later. Only a literal integer target index may be forgotten at
  `=`. A field of a source variable also blocks a later call, since an
  error in the field can precede one in the call.
- A call that returns a value, `len` included, is outside the subset,
  exit 3 (#206), after inference (`TypedScope.boundValue`). A call that
  does not resolve is left for the checker. A free function that the program
  does not declare gets the wrong class there (#1135).
- The bound name is `__call_refN`, an identifier the source does not use,
  so `--print` output reads back to the same program with no printer rule.
  A diagnostic may name it. The parser records each generated name so a
  user binding with the same prefix keeps its meaning.

## What is left

The rejected positions above need the call to stand inside the expression.
That takes a place form for the location a call names, `Place.deref` in the
plan on #83: a new constructor of `Core.Place`. It changes `Place.sourceSyntax` and `stripPlace`. It replaces the parser's binding. It is also the form
that assigning to the call itself (#1010) can use.

## Rejected

- Hoisting every call before its statement: `print(arg(2), same(p).a)`
  would run `same` first.
- A reserved callee name for each field: it repeats index, method and copy
  on expressions.
