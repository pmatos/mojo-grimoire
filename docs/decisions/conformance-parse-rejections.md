# Current decisions: rejections the compiler makes while parsing

This page continues [conformance.md](conformance.md) with the rejections
the compiler makes while it parses a program. The suite cannot compare a
model syntax error, exit 3, with a compiler result, so each of them is
pinned by a `#guard` test and has no suite program.

## The list

A program that the compiler rejects while parsing, and that the model
rejects with a syntax error, is pinned by a `#guard` test in
`lean/MojoGrimoireTest/Parse/`, not by a suite program. The runner never
matches a model syntax error, exit 3, with a compiler result, so no suite
program can hold such a rejection. The human ruled this on 2026-11-18
(#104).

The rejections it covers are below, each with the compiler's first error,
probed against Mojo 1.2.0 on 2026-11-18 and again against the nightly
1.3.0.dev2026111905 on 2026-11-19, which gives the same first errors, and
the guard that pins the
model's side, named by its file and program. The guards run in every
build. When the Mojo pin moves, build each program again with the new
compiler and compare its first error with this list
([moving the pin](#moving-the-pin)).

| Program | Compiler's first error | Guard |
|---|---|---|
| `def f(read x: Int)` | 'read' was removed; use 'imm' | `Conventions.lean`: `withF "read x: Int"` |
| `def f(imm: Int)` | expected argument name | `Conventions.lean`: `withF "imm: Int"` |
| `def f(_: Int)` | expected argument name | `Conventions.lean`: `withF "_: Int"`, `withF "imm _: Int"`, `withF "mut _: Int"`, `withF "var _: Int"`, `withF "ref _: Int"`, `withF "out _: Int"`, `withF "deinit _: Int"` |
| `def f(owned xs: Int)` | expected ')' in argument list | `Conventions.lean`: `withF "owned xs: Int"` |
| `var y = x^ * 2` | can't use starred expression here | `XorCaret.lean`: `withX "var y = x^ * 2"` |
| `var y = x^ == 3` | prefix '==' is only valid in a pattern | `XorCaret.lean`: `withX "var y = x^ == 3"` |
| `var break = 1` | unexpected token in expression | `Subset.lean`: `inMain ["var break = 1", "print(break)"]` |
| `def g(continue: Int)` | expected argument name | `Subset.lean`: `"def g(continue: Int):"` |
| `def break() -> Int` | 'break' cannot be used as a function name in this context | `Subset.lean`: `"def break() -> Int:"` |
| `var break: Int`, a field | expected name for 'var' declaration | `Subset.lean`: `"    var break: Int"` |
| `var pass = 1` | unexpected token in expression | `Subset.lean`: `inMain ["var pass = 1", "print(pass)"]` |
| `def pass() -> Int` | 'pass' cannot be used as a function name in this context | `Subset.lean`: `"def pass() -> Int:"` |
| `var True: Int`, a field | expected name for 'var' declaration | `Subset.lean`: `"    var True: Int"` |
| `fn g(n: Int) -> Int` | 'fn' has been removed; use 'def' instead | `RemovedFn.lean`: `"fn g(n: Int) -> Int:"` |
| `fn get(self) -> Int`, a method | 'fn' has been removed; use 'def' instead | `RemovedFn.lean`: `"    fn get(self) -> Int:"` |
| `fn h() -> Int`, nested in `main` | 'fn' has been removed; use 'def' instead | `RemovedFn.lean`: `"    fn h() -> Int:"` |
| `var fn = 1` | 'fn' has been removed; use 'def' instead | `RemovedFn.lean`: `"    var fn = 1"` |
| `def f(x: Int, out r: Int) -> Int` | functions must not declare both an 'out' argument and a return type | `Overloads.lean`: `readLines ["def f(x: Int, out r: Int) -> Int:" …]` |
| `def __init__(out self) -> Int` | functions must not declare both an 'out' argument and a return type | `FieldwiseRepeat.lean`: `readLines ["@fieldwise_init" … "def __init__(out self, var x: Int) -> Int:" …]` |
| `def __init__(out self, out r: Int)` | function may not have multiple 'out' arguments | `Overloads.lean`: `readLines ["struct S:" … "def __init__(out self, out r: Int):" …]` |

The four rows for `break` and `continue` were probed against the
nightly alone, on 2026-11-22 (#268), and the three for `pass` and `True`
on 2026-11-25 (#278). The four rows for `fn` were probed against the nightly alone on
2026-12-02 (#434). Where `fn` starts a declaration with a name, or
stands where an expression is expected, the first error is "'fn' has
been removed; use 'def' instead"; where a statement starts with `fn` and
no name follows, as `fn()` or `fn` alone, it is "expected function
name", at the same line.
The `_` row was probed against the nightly alone on 2026-12-07 (#406).
The three `out` rows were probed against the nightly alone on 2026-12-08
(#448); the model reads `out` in a parameter list but rejects these shapes
as the compiler fails to parse them.

`x^ + 1` and `x^ 5`, which #54 also pins as syntax errors, are not on the
list: the compiler builds them and prints `2` and `6`. They are outside the
subset, not rejections.

Rejected: changing `scripts/conformance.py` so that a model syntax error
agrees with a compiler parse error, and holding these programs in
`tests/conformance/rejected/` under a class of `diagnostics.json`. It
changes the checking machinery for programs that the guards already pin.
