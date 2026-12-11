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
by the model at the line of the word.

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

Two shapes of `lambda` differ, since the compiler reads `lambda:` as a
lambda expression (#1012, an entry of Appendix A): `def f() -> lambda:`,
whose error it reports on the next line, where the body stands, and
which the guard leaves out; and `var lambda: Int = 1`, also `var lambda: Int`
and `ref lambda: Int = x`, whose first error is "cannot implicitly convert
'AnyStruct[Int]' value to 'None' in return value", `typeMismatch`, where
the model gives a syntax error at the same line. A method named by any of these words, and the name after
`.`, are accepted on both sides: the method runs and `s.class` is
`unknownAttribute`, pinned by the same file. `alias`, `classy`,
`_class`, `Class`, `matchy`, `Match`, `None_` and `_None` are names in
every position on both sides. `mut`, `out`, `deinit` and `raises`, which
the compiler takes as names outside a convention, stay keywords in the
model (#78).

## Semicolons

The compiler reads simple statements that `;` separates on one line
(#780, [semantics-parser.md](semantics-parser.md#the-parser-and-the-driver)),
and fails to parse these uses of `;`, probed against the nightly
1.3.0.dev2026111905 on 2026-12-10. Each guard is in `Semicolons.lean`,
where `main` starts on line 1 and its body on line 2.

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

## Struct bodies and docstrings

The compiler reads a struct's body on the line of its `:` (#925), a
struct's docstring alone on the first line of its body and a field's
alone on the line after the field (#939), and `"""` strings that span
lines, and fails to parse these, probed against the nightly
1.3.0.dev2026111905 on 2026-12-11. Each guard is in `StructBodies.lean`,
where `withMain` puts a `main` after the struct.

| Program | Compiler's first error | Guard |
|---|---|---|
| `struct S: def f(self): pass`, `struct S: var x: Int; def f(self): pass` | 'def' statement must be on its own line | `syntaxErr (withMain ["struct S: def f(self): pass"]) 1 …` and one more |
| `struct S: """Doc."""` | body must not be empty; use 'pass' or check that the lines below are indented | `syntaxErr (withMain ["struct S: \"\"\"Doc.\"\"\""]) 1 empty` |
| `struct S: """Doc."""; var x: Int` | bare expressions must not appear within structs; use 'var' for a field or move this into a method body | `syntaxErr (withMain ["struct S: \"\"\"Doc.\"\"\"; var x: Int"]) 1 bare` |
| `struct S: var x: Int`, then a deeper `var y: Int` | definition isn't on its own line at the correct indentation | `syntaxErr (withMain ["struct S: var x: Int", "    var y: Int"]) 2 …` |
| A second docstring after the struct's or a field's, a docstring after `pass`, a method, `var x: Int;` or `var x: Int; pass`, and `"""A."""; var y: Int` after a field | bare expressions must not appear within structs; … | `syntaxErr (withMain ["struct S:", "    \"\"\"Doc.\"\"\"", "    \"b\"", "    var x: Int"]) 3 bare` and seven more |
| A body that holds only the struct's docstring, before another declaration | body must not be empty; … | `syntaxErr (withMain ["struct S:", "    \"\"\"Doc.\"\"\""]) 2 empty` |
| A body that holds only a docstring over two lines | unterminated string, at the closing `"""` | `syntaxErr (withMain ["struct S:", "    \"\"\"Doc.", "    more.\"\"\""]) 3 empty` |
| `print("""a` and no closing `"""`; `print("""a`, then `b""", """c`, which closes one string and opens another | unterminated string, at the line where the open string opens | `syntaxErr ["def main():", "    print(1)", "    print(\"\"\"a", "    print(2)"] 3 "unterminated string"` and one more |

For a body that holds only a docstring over two lines, the pin's first
error is "unterminated string" at the closing `"""`, which closes the
string; its second error is "body must not be empty", which the model
gives at that line. Both reject the program while parsing.

## Bodies that hold only a docstring

A function's, a method's or a struct's body that holds only its
docstring, any string literal alone on its line, is "body must not be
empty", at the docstring's last line, when any token follows it in the
file; at the end of the file, after which only blank lines, whitespace
and comments stand, the pin accepts it, and so does the model (#980). A
later line at the top level that starts no declaration is the pin's
first error, before any error in a body, and the model's first error
too; a later `trait` or `comptime` is a declaration.
Probed against the nightly 1.3.0.dev2026111905 on 2026-12-11; each guard
is in `DocstringBodies.lean`, where `callF` and `printOne` are a `main`.

| Program | Compiler's first error | Guard |
|---|---|---|
| `def f():`, then `"""Doc."""`, before `main` | body must not be empty; use 'pass' or check that the lines below are indented | `empty (["def f():", "    \"\"\"Doc.\"\"\"", ""] ++ callF) 2` and four more |
| `def f(): """Doc."""` and `def f(): "Doc."`, on the line of the `:`, before `main` | body must not be empty; … | `empty (["def f(): \"\"\"Doc.\"\"\"", ""] ++ callF) 1` and one more |
| `def f() -> Int:` and `def f() raises -> Int:`, then `"""Doc."""` | body must not be empty; … | `empty (["def f() -> Int:", "    \"\"\"Doc.\"\"\"", ""] ++ printOne) 2` and one more |
| `"""Doc."""`, then a comment line, or with a comment on its line | body must not be empty; … | `empty (["def f():", "    \"\"\"Doc.\"\"\"", "    # c", ""] ++ callF) 2` and one more |
| A docstring over two lines, before `main` | unterminated string, at the closing `"""` | `empty (["def f():", "    \"\"\"Doc", "    more.\"\"\"", ""] ++ callF) 3` |
| A method's, before a field or `main`, an initializer's, and a method's on the line of the `:` | body must not be empty; … | `empty (printOne ++ ["", "struct S:", "    def f(self):", "        \"\"\"Doc.\"\"\"", "    var x: Int"]) 6` and three more |
| A struct's single-quoted docstring, or one before another struct | body must not be empty; … | `empty (["struct S:", "    \"Doc.\""] ++ printOne) 2` and one more |
| `struct S: """Doc."""`, then `; var x: Int` | unexpected token in expression | `syntaxAt (printOne ++ ["", "struct S: \"\"\"Doc.\"\"\"", "    ; var x: Int"]) 5` |
| A body that holds only a docstring, then a later line at the top level: a string, an expression, a `var`, an `alias` or a call | expressions must not appear at file scope; …, or global variables are not supported; …, at that line | `syntaxAt (printOne ++ ["", "def f():", "    \"\"\"Doc.\"\"\"", "\"\"\"tail\"\"\""]) 6` and eight more |

For a docstring over two lines, the pin's first error is "unterminated
string" at the closing `"""`, and its second "body must not be empty";
the model gives the second at that line, as for a struct's.
