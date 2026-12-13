# Current decisions: rejections of struct bodies and docstrings

This page continues [conformance-parse-rejections.md](conformance-parse-rejections.md)
with the rejections the compiler makes while it parses a struct's body or
a docstring. As there, each is pinned by a `#guard` test and has no suite
program.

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
later file-scope expression, a missing or forbidden declaration name,
or a semicolon at column zero takes precedence over that error. A named
`trait`, `comptime` declaration or malformed named signature leaves the
empty-body error first. So does a line containing only `pass`, `break`,
`continue` or `...`, including when semicolons separate them.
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

Following a docstring-only body, `def ():`, `def return():`,
`struct None:` and `trait :` report the declaration name error first.
`def g:` reports the earlier empty body. A column-zero `; pass` after a
later declaration is an error at the semicolon. `break; pass` leaves the
earlier empty body first, and `pass; print(2)` reports the expression
at file scope. The guards in `DocstringBodies.lean` cover these cases.

For a docstring over two lines, the pin's first error is "unterminated
string" at the closing `"""`, and its second "body must not be empty";
the model gives the second at that line, as for a struct's.

## String literals

Single and double quotes work alike on the pin (#1009). Three matching
quotes open a multiline string. The other kind of quote, a shorter run
inside a triple-quoted string, indentation and `#` are literal text.
A backslash escapes either quote or another backslash. At a physical
line break it continues the string, even with one opening quote, dropping
the break and preserving any following spaces. The token after the closing
delimiter is on the physical line of that delimiter. A decoded `\n` does
not advance the source line.

The `quoted_string_*` programs cover the delimiters in `print`, in a
final function whose docstring is its entire body, and in struct, field
and method docstrings. They also cover `\a`, `\b`, `\f`, `\n`, `\r`, `\t`,
`\v`, octal escapes with up to three digits and `\x`, `\u` and `\U` with
two, four and eight hex digits. Numeric escapes denote Unicode scalars.
For example, `\777` gives U+01FF and `\xE9` gives `é`. The source printer
uses escaped double-quoted strings, including for a value that ends with
`"` or contains `"""`. String values outside `print` are still outside
the subset (#238).

`MojoGrimoireTest/Parse/QuotedStrings.lean` checks the decoded characters,
source round trips and syntax errors. The pin reports an unterminated
string at its opening line, even with a bad escape. In a closed string
the last bad escape wins. An unknown escape, a short Unicode escape,
a surrogate or a code point above U+10FFFF names the line of its
backslash. A malformed `\x` escape names the opening line instead.

### Adjacent string literals

In an expression, adjacent literals form one string (#1205). The
`adjacent_string_*` programs record both `print("a" "b")`, which prints
`ab`, and `print("a", "b")`, which prints `a b`. Delimiters can differ
and there need be no space between them. A comment and a physical
line break inside the parentheses still leave the literals adjacent.
Each literal contributes its decoded text, so in `'\\' 'n'` the two
characters stay a backslash and an `n`.

`Parse.primary` joins the tokens only in an expression. In particular,
`"a" "b"` at the start of a function body is an unused value, which the
pin warns about and which is outside the subset (#238). A docstring
takes a single token. The same pair before or after a field gives
"bare expressions must not appear within structs". The guards in
`QuotedStrings.lean` also cover `print(("a") "b")`, where the inner
closing parenthesis breaks adjacency.
