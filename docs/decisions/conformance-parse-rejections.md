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
1.3.0.dev2026111905 on 2026-11-19 and the nightly
1.4.0.dev2026121305 on 2026-12-14, which give the same first errors, and
the guard that pins the
model's side, named by its file and program. The guards run in every
build. `tests/parse/` holds programs for each row, so a PR that adds a row
adds its programs ([moving the pin](conformance-pin.md#parse-rejections)).
The list includes
[struct bodies and docstrings](conformance-parse-docstrings.md). Which
of several errors comes first is on
[parse order](conformance-parse-order.md).

| Program | Compiler's first error | Guard |
|---|---|---|
| `def f(read x: Int)` | 'read' was removed; use 'imm' | `Conventions.lean`: `withF "read x: Int"` |
| `def f(imm: Int)` | expected argument name | `Conventions.lean`: `withF "imm: Int"` |
| `def f(mut: Int)`, `def f(out: Int)`, `def f(deinit: Int)` | expected argument name | `Conventions.lean`, the `withF` guard over `["mut", "out", "deinit"]` |
| `def f(mut ref: Int)`, `def f(var var: Int)` | argument already has a convention specified | `Conventions.lean`, the `withF` guard over both pairs |
| `def f(raises)` | argument type must be specified | `Conventions.lean`, `withF "raises"` |
| `def f(_: Int)` | expected argument name | `Conventions.lean`: `withF "_: Int"`, `withF "imm _: Int"`, `withF "mut _: Int"`, `withF "var _: Int"`, `withF "ref _: Int"`, `withF "out _: Int"`, `withF "deinit _: Int"` |
| `def _() -> Int` | '_' cannot be used as a function name in this context | `Subset.lean`: `"def _() -> Int:"` with `print(_())` or `print(_)` |
| `struct _(Movable)` | expected struct name | `Subset.lean`: `"struct _(Movable):"` |
| `var _: Int`, a field | expected name for 'var' declaration | `Subset.lean`: `"    var _: Int"`, also `"struct S: var i: Int; var _: Bool"` |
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

The three rows after `imm` were probed on the nightly on 2026-12-12
(#78). It also requires a name after `mut`, `out` and `deinit` when
the convention stands alone or follows another parameter. The same guard
covers all four forms of each convention.

The three rows for `_` as a free function, struct or field name were
probed on the nightly on 2026-12-12 (#770). A method may be named `_`
(`structs/method_named_discard`).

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

## Reserved words and unbindable names

The compiler reserves words beyond the keywords above, and fails to
parse a declaration that binds `None` or
`__is_run_in_comptime_interpreter`, probed against the nightly
1.3.0.dev2026111905 on 2026-12-11 (#929, #921) for every word below in
every position of the guards. Each guard is in `ReservedNames.lean`,
where `bindings w` holds a variable, a typed variable, a `ref` binding,
a parameter, a `var` parameter, a `mut` parameter, a field, a function
and a struct named `w`, and `uses w` an assignment, an operand, a type,
a result type and a conformance; each program's error is at the line of
`w`, as the compiler's is. Where a type, a conformance or an operand
starts with `not`, `var`, `ref`, `async`, `await` or `comptime`
(`expressionKeywords`), the compiler reads an expression or a pattern of
the word's own and reports the token after it, which inside brackets may
stand on a later line, probed on 2026-12-11 with the word alone on a line
of `print(x +` … `)`, `List[` … `]` and `struct S(` … `)`; the model
reports that token's line too (`operandLines` in the same file). A
parameter whose name is on a line after the `,` is reported by the
compiler at the line of the `,` ("expected argument name" at its end), and
by the model at the line of the word (#1557).

| Program | Compiler's first error | Guard |
|---|---|---|
| `var class = 1`, `var class: Int = 1`, `ref class = x`, `class = 1`, `print(x + class)`, for `class`, `case`, `match`, `as`, `assert`, `del`, `from`, `global`, `import`, `in`, `is`, `nonlocal`, `raise`, `trait`, `try`, `with`, `yield`, `except`, `finally`, `for`, `__extension`, `__mlir_region`, `__match`, `__enum` | unexpected token in expression; for `class = 1`, `trait = 1`, `__extension = 1`, `__enum = 1`, `import = 1`, `from = 1`, `try = 1` and `__mlir_region = 1` a message of the statement the word starts, such as "classes are not supported yet" | `reservedWords.all fun w => (bindings w ++ uses w).all …` |
| `var comptime = 1`, `var lambda = 1`, `var async = 1`, `var await = 1` | expected '(' after 'comptime'; expected ':' in lambda expression; expected '(' for argument list; unexpected token in expression | the same |
| `def f(class: Int)`, `def f(var class: Int)`, `def f(mut class: Int)` | expected argument name | the same |
| `var class: Int`, a field | expected name for 'var' declaration | the same |
| `def class() -> Int` | 'class' cannot be used as a function name in this context | the same, and `readError ["def None() -> Int:" …]` |
| `struct class(Movable)` | expected struct name | the same |
| `var x: class`, `def f() -> class`, `struct S(class)` | unexpected token in expression, or the message of the construct the word starts | the same |
| `var None = 1`, `var None: Int = 1`, `ref None = x`, for `None` and `__is_run_in_comptime_interpreter` | 'var' patterns are only valid on the left side of an assignment; 'ref' patterns are only valid on the left side of an assignment | `unbindableNames.all fun w => (bindings w).all …` |
| `def f(None: Int)`, `def f(var None: Int)`, a field, a function, a struct named `None` | expected argument name; expected name for 'var' declaration; 'None' cannot be used as a function name in this context; expected struct name | the same |

In a result type, `lambda:` starts a lambda expression (#1012).
For `def f() -> lambda:` followed by an indented `return 1`, both sides
report a syntax error on the line of `return`. This holds for methods
and reference results too. Blank lines and comments do not count as a
body. With no body the error is at the end of the file. The
`ReservedNames.lean` guards include these cases.

For `var lambda: Int = 1`, `var lambda: Int` and `ref lambda: Int = x`,
the compiler reports "'var' patterns are only valid on the left side of an
assignment", or the same for `ref`, on the declaration line, where the
model reports its syntax error. The nightly 1.3.0.dev2026111905 took `Int`
as a lambda body and reported a `typeMismatch` (#1012).

A method named by any of these words, and the name after
`.`, are accepted on both sides: the method runs and `s.class` is
`unknownAttribute`, pinned by the same file. `alias`, `classy`,
`_class`, `Class`, `matchy`, `Match`, `None_` and `_None` are names in
every position on both sides.

Other words, such as `enum`, are
[on their own page](conformance-parse-order.md#more-reserved-words).

## Semicolons

The compiler reads simple statements that `;` separates on one line
(#780, [semantics-parser.md](semantics-parser.md#the-parser-and-the-driver)),
and fails to parse these uses of `;`, probed against the nightly
1.3.0.dev2026111905 on 2026-12-10. Each guard is in `Semicolons.lean`,
where the body of `main` starts on line 2.

| Program | Compiler's first error | Guard |
|---|---|---|
| `; print(1)`, a `;` where a statement starts | unexpected token in expression | `syntaxAt (inMain ["; print(1)"]) 2` |
| `;` alone, the first line of a block | unexpected token in expression | `syntaxAt (inMain [";", "print(1)"]) 2` |
| `i += 1;; print(i)`, `print(1);;`, `print(1); ;` | unexpected token in expression | `syntaxAt (inMain ["var i = 0", "i += 1;; print(i)"]) 3` and two more |
| `if True:; print(1)`, `else:; …`, `def f():; pass` | unexpected token in expression | `syntaxAt (inMain ["if True:; print(1)"]) 2` and four more |
| `print(1); else: print(2)`, `x = 1; elif x: …` | unexpected token in expression | `syntaxAt (inMain ["var x = 1", "if x == 1: print(1); else: print(2)"]) 3` |
| `return;`, `return ; print(1)` | unexpected token in expression | `syntaxAt ["def f():", "    return;", …] 2` |
| `def main(); print(1)` | expected ':' in function definition | `syntaxAt ["def main(); print(1)"] 1` |
| `print(1; 2)`, `[1;2]` | expected ')' in call argument list, expected ']' in list expression | `syntaxAt (inMain ["print(1; 2)"]) 2` |
| `var x = 1; if x == 1: print(x)` | 'if' statement must be on its own line | `syntaxErr (inMain ["var x = 1; if x == 1: print(x)"]) 2 …` |
| `var x = 1; while x < 3: x += 1`, `if True: while False: pass` | 'while' statement must be on its own line | `syntaxErr (inMain ["var x = 1; while x < 3: x += 1"]) 2 …` |
| `print(1); def g(): pass`, `def f(): pass; def g(): pass` | 'def' statement must be on its own line | `syntaxErr (inMain ["print(1); def g(): pass"]) 2 …` |
| `print(1); struct T: pass` | 'struct' statement must be on its own line | `syntaxErr (inMain ["print(1); struct T: pass"]) 2 …` |
| `var y = 0; match = 1`, `if True: match = 1` | 'match' statement must be on its own line | `syntaxErr (inMain ["var y = 0; match = 1"]) 2 …` and one more |
| `print(1); fn g(): pass`, `if True: fn g(): pass` | 'fn' statement must be on its own line | `syntaxErr (inMain ["print(1); fn g(): pass"]) 2 …` |
| `; var x: Int`, `var x: Int;;`, fields | unexpected token in expression | `syntaxAt ["struct S:", "    ; var x: Int", …] 2` |
| `var x: Int; def f(self): pass`, a field | 'def' statement must be on its own line | `syntaxErr ["struct S:", "    var x: Int; def f(self): pass", …] 2 …` |
| `"""d"""; var x: Int`, `"""d""" var x: Int`, `"d" pass`, `var x: Int; print(1)`, fields | bare expressions must not appear within structs; use 'var' for a field or move this into a method body | `syntaxAt ["struct S:", "    \"\"\"d\"\"\"; var x: Int", …] 2` and four more |
| `struct S:;`, `@fieldwise_init;` | unexpected token in expression, unexpected tokens after decorator, each need to be on their own line | `syntaxAt ["struct S:;", …] 1` and one more |

## A `;` that starts a line

The compiler takes a `;` that starts a line as the end of the simple
statement on the line before when it stands right of the innermost `if`,
`def` or `struct` around that statement, a `while` not counting (#906,
[semantics-parser.md](semantics-parser.md#the-parser-and-the-driver)).
It fails to parse the other shapes below, probed against the nightly
1.3.0.dev2026111905 on 2026-12-11. Each guard is in `LineSemicolons.lean`,
where `main` starts on line 1 and its body on line 2.

| Program | Compiler's first error | Guard |
|---|---|---|
| `if x == 1: print(1)`, then `; print(2)` at the `if`'s column | unexpected token in expression | `syntaxAt (inMain ["var x = 1", "if x == 1: print(1)", "; print(2)"]) 4` |
| `; print(x)` at the `if`'s column after an `else` or an `elif` block, or at a nested `if`'s column | unexpected token in expression | `syntaxAt (inMain [… "else:", "    x = 3", "; print(x)"]) 7` and two more |
| `;` left of an `if`'s column, after its block or inside a `while`'s, or left of a method's `def` | statement indentation must match the rest of the block; adjust to align | `syntaxAt ["def main():", "    if False:", "        print(1)", "  ; print(2)", …] 4` and two more |
| `;` at column 1 after `main`'s body, or at a struct's column after a field | unexpected token in expression | `syntaxAt ["def main():", "    print(1)", ";"] 3` and one more |
| `print(1);`, then `;`; `print(1)`, `;`, then `; print(2)`; `;;` | unexpected token in expression | `syntaxAt (inMain ["print(1);", ";"]) 3` and two more |
| `;` after a function's docstring, on lines of their own or on the line of `def main():`, or after a struct's docstring | unexpected token in expression | `syntaxAt (inMain ["\"\"\"Doc.\"\"\"", "; print(2)"]) 3` and two more |
| `print(1)`, `; print(2)`, then a deeper `print(3)` | statement indentation must match the rest of the block; adjust to align | `syntaxAt (inMain ["print(1)", "; print(2)", "    print(3)"]) 4` |
| `; if True: print(2)`, `; while False: pass`, `; def f(self): pass` after a field | 'if' statement must be on its own line, and so for `while` and `def` | `syntaxErr (inMain ["print(1)", "; if True: print(2)"]) 3 …` and two more |

The deeper plain line after a one-line `if`, `if True: print(1)` then
`    print(2)`, is no parse error on the pin, which swallows the line: a
compiler bug (#930), whose fixed compiler rejects it, as the guard
`syntaxAt (inMain ["if True: print(1)", "    print(2)", "print(3)"]) 3`
holds.

The rejections of struct bodies and of docstrings continue in
[conformance-parse-docstrings.md](conformance-parse-docstrings.md).

## Integer literals

Probed for #1331 on 2026-12-16 with Mojo `1.4.0.dev2026121305`, at the
default level and `-O0`. `IntegerLiterals.lean` places each spelling in
`print(…)` on line 2 of `main`. Its `syntaxAt` guards check the first
error's line. The `tokens` guards check where adjacent tokens split.

| Argument | First error on the pin | Guard |
|---|---|---|
| `01`, `09` | decimal integer literals must not use leading zeros; add '0o' for octal literals | `syntaxAt` on `01` and `09` |
| `0b`, `0B___`, `0b2` | no digits specified for binary literal | `syntaxAt` on `0b` and its variants |
| `0o`, `0O__`, `0o8`, `0or True` | no digits specified for octal literal | `syntaxAt` on `0o` and its variants |
| `0x`, `0X__`, `0xg` | no digits specified for hex literal | `syntaxAt` on `0x` and its variants |
| `007`, `0_1`, `000_1`, `0b102`, `0o78` | expected ')' in call argument list | `tokens` and `syntaxAt` on adjacent integers |
| `0xffz`, `1_2abc`, `0_xF`, `0x1and True` | expected ')' in call argument list | `syntaxAt` on an adjacent name |
| `0x1.2`, `0o7.5`, `0b1.copy()`, `0xff.copy()`, `0b1e2`, `0o4E2`, `0x1j` | expected ')' in call argument list | `syntaxAt` on a dot or a suffix |

A nonzero digit immediately after the initial zero and a prefix with no
digit are errors in the file's text. In `007` and `0_1` the zero token
ends before the nonzero digit, so the error belongs to the call. A digit
outside the base after valid digits also starts a second token. With an
earlier function containing `print(1 +)` on line 2, the `earlier` guards
put the text errors on line 5 first. For the other cases that error in
the earlier function wins, as in [parse order](conformance-parse-order.md).

The split-line guards put the break after `0xff.copy`, `0b11.` or
`0o7.` and finish with `()`, `copy()` or `5` on line 3. Each still fails
on the prefix letter on line 2 with "expected ')' in call argument list".
A dot or a suffix starting with `e`, `E`, `j` or `J` after the last
digit or underscore of a prefixed number leaves its base letter to start
a name. In `0x1e+2` the `e` is a hex digit.

For a break after `1_2.copy`, `1_2.`, `00_0.`, `123.copy`, `0.` or
`123.`, the `rejectsInOrder` guards also get "expected ')' in call
argument list" on line 2. That dot is a `decimalPoint`. A space or a
closing parenthesis before the dot leaves a member access (#206). A
break after `1_2 .`, `(1_2).`, `0xff .` or `name.` followed by `5` gives
"expected name in attribute reference" on the line of the dot. All
these paired guards give the earlier declaration's line 2 first.

`scanInteger` returns the natural number and unconsumed characters.
`decimalSuffix` keeps the split tokens for fractions and signed exponents
until #1028. Their digits cannot start an integer. In the paired guards
from `.01` to `1E+0x`, line 2 wins with "unexpected token in expression".
In those from `01.1` to `0b1.e-01`, the integer's error on line 5 wins:
`1e-01` has exponent digits, but `e-01` subtracts a malformed integer. A
malformed exponent, such as `1_0e` or `1e- 01`, gives "expected a digit
after the exponent" in the file's text (#1028).

After any attached decimal point, take dots in threes. In the guards
from `...01` to `0xff...0x`, line 5's integer error wins. From `..01`
to `0xff....0x`, line 2's earlier error wins.
