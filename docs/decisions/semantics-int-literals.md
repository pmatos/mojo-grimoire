# List literals in scalar contexts

This continues [the array rules](semantics-lists.md#arrays) with
conversions to `Int` and the order of errors in arithmetic expressions.

- A literal that initializes a declared variable, a place or a result of
  a type that is neither a list nor an array, a struct or a `Bool`, is
  `noMatchingInit`, since that type has no initializer from a list
  literal.
- An `Int` has one. Mojo's `Int` is `SIMD[DType.int, 1]`
  (`std/simd.mojo:111` at the nearest public commit of the pinned
  nightly), whose `__list_literal__` initializer (`std/simd.mojo:1081`)
  takes the elements as `Int`s. So a literal `[e]`
  of one `Int` element, where an `Int` is expected, is the value of `e`.
  The human ruled on 2026-11-18 that the model follows the compiler here
  (#103). The probes of that day show where an `Int` is expected: the
  declared type of a variable, the type of a place assigned to, a
  function's result, a parameter of any convention but `mut`, which needs
  a place, an initializer's or a method's parameter, `append` and
  `pop(i)` on a `List[Int]`, an index, and the element type of an
  enclosing literal, so `var xs: List[Int] = [[1], [2]]` is `[1, 2]` and
  `var x: Int = [[1]]` is `1`. An operator other than `and` and `or`
  expects an `Int` of either operand when the other is an `Int`: `x + [2]`
  and `[2] - x` are `Int`s, and `x < [2]`, `[2] < x` and `[1] == x`
  `Bool`s. Mojo 1.2.0 read a literal on the left as an `Int` for the
  arithmetic operators only; the pinned nightly reads `[2] < x` and
  `[1] == x` so too (#160). Where nothing is expected, such as the argument of
  `List[Int](…)`, the operand of `-`, `and` or `or`, or `print`, the
  literal stays an array.
- The compiler reads `[e]` as it reads the operand `e`: a place in it is
  read once every operand of the operation is evaluated, so
  `[x] + bump(x)`, with `bump` changing `x`, reads the changed `x`, a
  later operand that moves or invalidates the place is rejected, and a
  value whose last use is the place is destroyed after the other
  operands. Inference therefore puts `e` in the literal's stead. Passed
  `mut` or `ref`, the literal is a temporary instead: `bump([x])` and
  `bump([pick(x)])`, with `bump` taking `mut`, are rejected, and passed
  `ref`, the temporary is filled from `e` when the call is made, after
  its other arguments, so `both([x], bump(x))` sees the changed `x`, but
  a reference that `pick([x])` returns does not see a later change. A literal returned by a
  function that returns a reference is no place either. A literal
  made only of literals and operators stays, typed `Int`: the compiler
  does not compute an index that holds one when it compiles the program,
  so `xs[[-1]]` and `arr[[2]]` fail only at run time.
- An element that is not an `Int`, `[True]`, fits no initializer of `Int`
  (`noMatchingInit`), and passed to a function, or as the right operand of
  an operator other than `and` and `or`, it is a type mismatch, but for
  an integer literal's operator, whose overloads none fits
  (`noMatchingMethod`, #88). As the
  left operand of an arithmetic operator, `[True] + x`, or an operand of
  `and` and `or`, `x or [True]`, the compiler reports that the array has
  no `__add__` or `__bool__`, `missingMethod` (#176).
- A literal on the left of an arithmetic operator that holds a place
  whose value cannot be copied implicitly is built on its own (#763).
  With `y: List[Int]` and `x: Int`, `[y] - x` and `[y, y] + x` report
  `implicitCopy` before the operator's misfit. The operands' own
  expressions are typed first, so `[y, missing] + x` reports the unknown
  name and `[y, x] + x` reports incompatible element types. A literal
  on the right still takes the type the operator expects, so
  `x + [y, y]` is a type mismatch (`order/arith_held_*`).
- A literal of any length but 1 where an `Int` is expected fits no
  initializer of `Int` either, and the model rejects it in every position
  (#153, #154). So does the pinned nightly, but for operands that it never
  instantiates: the right operand of `or` after a variable that holds
  `True`, dropped at `-O1` and above, a compiler bug (D-0014), and the
  operand after a literal `True or` or `False and`, dropped at every level, which
  the model leaves out as well (#346). Inference types it `Int`, and
  each of its elements, as SIMD's initializer takes them. The checker
  types each element without reading it, as the compiler does, and the
  first that is no `Int`, nor such a literal of `Int`s, is a misfit,
  before any element is read: `var z: Int; var y: Int = [z + 1, True]` is
  a type mismatch at `True`. Where a declaration, an assignment or a
  `return` initializes the `Int`, each element is typed and converted in
  turn, so the misfit comes before any later element's typing error
  (#1397). A literal with no misfit has its elements read, then the
  compiler fails SIMD's constraint "expected 1 elements in the SIMD list
  literal, found N" (`noMatchingInit`), so `var z: Int; print(rd([z, 2]))`
  is `uninitializedUse`. A misfit is reported by the position:

  | Position | No misfit, `[1, 2]`, `[]`, `[[1], [2]]`, `[x, x]` | Misfit, `[1, True]`, `[[1], True]`, `[True, False]` |
  | --- | --- | --- |
  | Initializes the `Int` where it stands: a declaration, an assignment to a variable, a field or an element, a `return`, an element of an enclosing literal there | `noMatchingInit` | `typeMismatch`: "cannot implicitly convert 'Bool' value to 'Int'", at the first element that does not convert (#1397) |
  | Initializes the `Int` as an argument: a construction `P(…)`, an element of an enclosing literal there | `noMatchingInit` | `noMatchingInit`: "no matching function in initialization" |
  | Converted: an argument of a function or a method, `append`, an operand of an operator other than `and` and `or` whose left operand is no integer literal, `+=` | `noMatchingInit` | `typeMismatch`: "cannot be converted from list literal to 'Int'" |
  | An index of a list or an array, the argument of `pop`, the right operand of an integer literal's operator | `noMatchingInit` | `noMatchingMethod`: "no matching method in call to '__getitem__'", as for `xs[True]` (#169) |

  A nested literal counts as one element: `rd([[1, True], 3])` is a type
  mismatch, `P([[1, True], 3])` and `[[1, True]]` in a declaration are
  `noMatchingInit`, and `rd([[1, 2], 3])` and `rd([[], 3])` are
  `noMatchingInit`. Mojo 1.2.0 accepted every literal of `Int`s of such a
  length, a compiler bug by a provisional ruling (#122,
  [D-0005](../conformance/decision-log.md)), which the nightly fixes. The
  nightly reports the failed constraint after every other error of the
  program, even one in a later function. The model reports it after every
  type error and every flow error, in the instantiation phase's order
  ([semantics-error-order.md](semantics-error-order.md#the-order-of-the-instantiation-phase), #170). Passed `mut`, any literal is a temporary, which the compiler
  reports as a value that may not change, `immutablePlace` (#81).
