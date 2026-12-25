# Current decisions: semantics, how a list copies, moves and destroys its elements

This page continues [semantics-list-methods.md](semantics-list-methods.md)
with what happens to the elements (#1891). The rule and its probes are in
[tests/sweep/list-members](../../tests/sweep/list-members/README.md).

- A list keeps its elements side by side, so a method that grows it,
  closes a gap or reorders it moves elements. An element whose struct
  declares a move initializer runs it once for each move, in the order of
  the rule. `MojoGrimoire.Interp.withMoves` runs these moves around the
  method, and only in a program that declares a move initializer, so that
  any other program does not pay for the walk over the elements. Rejected:
  moving elements in every program, which gives the same results and makes
  `append` slow. The probes of these moves are also in
  [tests/sweep/list-moves](../../tests/sweep/list-moves/README.md).
- The number of moves is part of the rule: `pop()` moves its element twice
  and `List[T](e)` moves each copy three times. They are what the pin
  does, not what the language promises, and the model follows the pin
  since a program can print them.
- `List[T](e)` borrows `e` and copies its elements (#1829). If `e` makes
  its value, that value dies once the list is done.
- `unsafe_set(i, v)` destroys the old element before `v` moves in.
- `extend` with an array or a view grows the list before it copies the
  elements.
- A list as a whole moves by its storage: its elements do not move.

## Written in the language

The constructors by keyword (`List[T](length=n, fill=v)`,
`List[T](capacity=n)`, `List[T](copy=xs)`, `List[T](move=xs^)`), the
operators `+`, `*`, `+=` and `*=`, `try_index` and `deinit_with` are
functions that the library declares in Mojo
(`MojoGrimoire.Parse.listSource`), as `min` and `swap` are
(`MojoGrimoire.Parse.functionSource`), one for each type of the elements. Every copy, move and destruction then follows from the methods they
call. Rejected: a case for each in the interpreter, which would write the
rule a second time.

- `Array[T, n](fill=v)` fills a list the same way, and a hidden method makes
  its elements the array's without a move.
- A call whose elements lack what the function needs is
  `violatedConstraint`, and a constructor that fits no form is
  `noMatchingInit`, once its arguments are typed.
- `T(copy=x)` and `T(move=x)` are calls of a hidden function that returns
  its `var` parameter (`MojoGrimoire.Core.copyMaker`), so the pass that moves
  a variable at its last use needs no rule for them
  (`tests/sweep/made-copies/README.md`). Rejected: a kind of expression of
  its own, which every pass and proof over expressions would have to know.
- `unsafe_uninit_length=n` leaves elements that hold no value
  (`MojoGrimoire.Interp.unsetOf`, #1226). Each part of one gets its value on
  its own. A use before that is outside the subset, and so is the end of one
  whose type has a destructor. Rejected: values of zero bytes, which the pin
  often shows, but which no program may rely on.
- Outside the subset: `stop` of `try_index` without `start`.

## Literals

A literal of a list or an array moves its elements into it when it is built,
wherever it stands (`MojoGrimoire.Interp.literalValue`). Rejected: moving
them where the literal is stored, which missed one that is an argument.
