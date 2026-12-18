# Current decisions: semantics, the parser and the driver

This page continues [semantics.md](semantics.md) with how the model reads a
`.mojo` file and runs it.

## The parser and the driver

`MojoGrimoire.Parse` reads a `.mojo` file into the core calculus, and
`mojo-grimoire FILE [--fuel N]` runs it (#23), and `mojo-grimoire --print
FILE` prints the program back as the parser reads it, before inference
(#499; [lean-model.md](lean-model.md#the-printer)). It fails with a syntax
error, line and message, on what it cannot read, and the constructs it
reads but the subset excludes end with exit 3 too
([semantics-subset.md](semantics-subset.md#outside-the-subset)). These choices hold:

- A struct's [conformance list](semantics-struct-traits.md) may be empty
  or join names with `&`. Its traits determine how it copies (#164, #862).
  `TrivialRegisterPassable` also makes the struct used by value, as `Int`
  is (`byValueIn`, `StructDecl.registerPassable`): a transfer `p^` of it
  has no effect, also before a field or a method, and a `read` argument or
  receiver is a copy, so it never clashes with another argument. Its
  rules on the declaration, register-passable fields and no destructor,
  are `traitConformance` (#217,
  [conformance-classes-traits.md](conformance-classes-traits.md)).
  The parser keeps trait names for lookup and `RegisterPassable`
  origins (#225). It accepts only the `@fieldwise_init` decorator on a
  struct. A function records `raises` for its type as a value and for
  calls that may raise. See [function values](semantics-function-values.md)
  and [error handling](semantics-returns.md#error-handling) (#418, #974).
- [A reference call](semantics-references-calls.md) in `f(p).a` runs at
  its operand (#83).
- `imm` is the immutable convention, which the checker calls `read`, as
  is a parameter with no convention; `var` is owned; `self` may omit its
  type. As in the compiler, `read` where a parameter starts, `imm` with no
  name after it, and `owned xs: T` are syntax errors, and `imm`, `read` and
  `owned` are names elsewhere (#68). A parameter named `_` under any
  convention is also a syntax error (#406).
- An expression on a line of its own is an expression statement; when it
  starts with unary `-`, `~` or `not`, the full expression is read as that
  statement. Prefix `~` binds like unary `-` (#978).
  `p += e`, `-=` and `*=` are `p = p op e`, or, when `p` is a
  struct, a call of its `__iadd__`, `__isub__` or `__imul__`, as inference
  decides ([semantics-operators.md](semantics-operators.md), #191);
  `print(...)` on a line of its own is the print statement, or, as
  inference decides, a call of a variable named `print`, or of a function or
  a struct of the program of that name when no such variable is in scope
  (#244); `_ = e` and `var _ = e` are the discard statement, which the
  compiler checks by reference (`checkExprAs` with `asRef`), so that a
  place and a call that returns a reference are neither copied nor moved,
  and whose `p^` it checks as a transfer but does not move (#250, #399).
  `_: T = e`, also written `var _: T = e`, is the same discard, whose
  value the compiler also checks against `T`; `ref _ = e` is `_ = e`, and
  `_: T` and `var _: T` do nothing (#401, #756). The parser keeps the
  typed forms as a declaration named `_`, which the checker, elaboration
  and the interpreter treat as the discard. None declares `_`, so a read of
  `_` after it, or `var _` alone, is
  [`unknownVariable`](conformance-classes.md#reads-of-the-discard-pattern);
  docstrings are skipped. A free function, parameter, struct or field
  named `_` is a syntax error (`nonDiscardName`, #406, #770). A method may
  be named `_`.
  `break` and `continue` are statements (#276), simple ones, so a `;`
  may follow either as it may any simple statement. As names, both are keywords: a variable, a parameter, a
  function or a field named either is a syntax error, as the compiler
  fails to parse it
  ([conformance-parse-rejections.md](conformance-parse-rejections.md)); a
  method's name and the name after `.` may be either word (#278).
  `Self` names the struct in its fields and methods, including nested
  types and `Self(…)` (#203). Before that, each name in a type that a
  variable or parameter hides is marked as `valueAsType`. Applied
  `List` and `Array` wait for the variable's type and become subscripts
  ([hidden types](conformance-classes-types.md#types-that-a-variable-hides),
  #193, #232).
- A block is a scope. A `var` or `ref` declared in the block of an `if`, an
  `else`, `while` or [`for`](semantics-loop-exits.md#range-loops) may
  shadow a name in an enclosing block from its declaration to the end of
  its block (#1017). After resolving `Self` and before inference, the
  parser gives each such declaration and each use in its scope a name
  of its own, `x$shadowK`, which no program can write (`unshadow`).
  Counters also get fresh names (#1029). A use before the declaration,
  its initializer included, stays the outer variable's. So `var x = x + 1`
  reads the outer `x`, and
  each variable dies after its own last use. A use renamed is a place, the
  callee of a call of the variable, or `print`, which is then the call of
  the variable named `print`. The checker and elaboration so still see a
  name that denotes one variable in its scope, and their proofs need no
  change. A declaration in the block that declares its name, or at the top
  of a body with a parameter's name, keeps the name and is the
  redefinition that the checker rejects as `duplicate`, as the pin does.
- A struct of the program whose name is that of a builtin type binds that
  name in every type of the program, wherever it stands: `Int` and `Bool`
  in a parameter, a result, a field, a variable and the elements of a
  `List[…]` or an `Array[…]` are the struct, before `Self` is resolved and
  before inference writes the types the program does not (`bindBuiltinNames`,
  #452). `NoneType` is read as a struct name, so a program's struct of that
  name binds as the others do; with no such struct, the compiler's
  `NoneType` is the type of `None`, which the model does not read, and it
  rejects the name as `unknownVariable`. No declaration binds `None`, so
  no struct takes it. A literal keeps the builtin type, which the struct
  does not take: `5` is an `IntLiteral` and `True` is a `Bool`, so
  `var x: Int = 5` is `typeMismatch` beside a struct named `Int`, and a
  `read` `Int` parameter of the struct is a location in an origin, as the
  compiler reports it. `Int(…)`, `Bool(…)` and `NoneType(…)` construct the
  program's struct where it is declared; with no such struct, `Int(…)` and
  `Bool(…)` are the compiler's builtin conversions, which the model does
  not read yet, and it rejects them as `unknownVariable` (#452's probe, #126).
  `List[…]` or `Array[…]` where the program declares a struct of that name
  is outside the subset: the compiler rejects the type argument with
  "'List' has no free parameters; remove the extra binding", which has no
  class, and the model exits 3 at the line of the name
  (`shadowApplication`). As a type, `List` or `Array` without `[…]` stays
  a syntax error, which the compiler accepts for the program's struct and for the
  standard library's type with an elided element type.
- A function, a method, an initializer or a destructor declared with
  `fn`, also after a decorator, and `fn` where a statement or an
  expression starts or as the name of a `var` or `ref` declaration, is a
  syntax error, "`fn` has been removed; use `def` instead", at its line,
  with exit 3: the compiler removed `fn` and fails to parse it (#434).
  The human ruled so on 2026-12-02. It is a syntax error, not a
  construct [outside the subset](#outside-the-subset):
  that list holds temporary exclusions of what the compiler accepts, while
  the compiler rejects `fn`, as it rejects `read` before a parameter, with
  the first errors listed in
  [conformance-parse-rejections.md](conformance-parse-rejections.md). A
  method may still be named `fn`, as any keyword (#278).
- The words the compiler reserves beyond the keywords of the core
  syntax, `reservedWords`, such as `class`, `match`, `in`, `lambda` or
  `__extension`, are keywords as `break` and `continue` are (#929); the
  words probed are listed in
  [conformance-parse-rejections.md](conformance-parse-rejections.md#reserved-words-and-unbindable-names).
  A variable, a `ref` binding, an assignment target, a parameter, a
  field, a function, a struct, a type, a conformance or an operand named
  by one gives exit 3 on its line. For a result starting with `lambda:`
  the error is at the body or end of file. A binding `var lambda: Int`
  stays outside the subset (#1012). Where a type, a conformance
  or an operand is read, `not`, `var`, `ref`, `async`, `await` and
  `comptime` start an expression or a pattern of their own, and the error
  is at the token after the word, as the compiler's (`expressionKeywords`). A declaration that binds
  `None` or `__is_run_in_comptime_interpreter` (`unbindableNames`) is
  one too (#921); `None = e` stays
  `immutablePlace` (#890). The compiler's first errors differ by
  position, "unexpected token in expression", "expected argument name",
  "expected name for 'var' declaration", "'W' cannot be used as a
  function name in this context" or "expected struct name", or name the
  construct that the word starts, as "expected '(' after 'comptime'";
  the model's message is "`W` is a keyword" or "`W` cannot be the name of
  a declaration", since no exit-3 message is compared, a routine choice.
  `alias` is a name. So are `mut`, `out` and `deinit` except where a
  parameter starts, and `raises` except just after the parameter list
  (#78). Each can name a method or follow `.`.
- An `out` parameter of a function or a method is the call's result: the
  caller does not pass it, and the call gives a value of its type (#448).
  `return e` initializes it with `e`, replacing the value assigned to it;
  a bare `return`, or falling off the end, leaves that value. The model
  reads `return e` as the assignment to the parameter and then a bare
  `return`. The compiler fails to parse a declaration that declares both
  an `out` parameter and a result (a `-> T`, `None` included), or two
  `out` parameters, and the model gives a syntax error in the same cases,
  at the declaration. A `return` of the `out` parameter by name parses,
  and the checker rejects it: the compiler reports `'out' argument cannot
  be returned by name`, only after the implicit copy of the value, so a
  `List` or a struct there is `implicitCopy` first, and the model reports
  `invalidReturn`, after the same copy error, when the value copies. A value the `return` moves out of
  the parameter, `return r^`, is that transfer, which initializes the
  parameter with the value it holds. A free function gives `notAMethod`
  for `__init__`, `__deinit__`, `__del__` or an operator name reserved
  for methods (`methodOnlyOperator`, #1174). A `main` with an `out`
  parameter, or any shape but no parameters and no result, is `noMain`, whose class the
  compiler's messages for a `main` of the wrong shape do not map; its
  message for a program with no `main` maps to it
  ([the entry point](conformance-classes-main.md)). A free function's `out`
  parameter named
  `self` is outside the subset: the compiler reads it as an out parameter
  named `self` and accepts it, and the model exits 3 at the declaration. A
  result the body builds field by field is a use of the result when every
  field is assigned (`uninitializedUse`), and uninitialized at the return
  when a field is not (`uninitializedAtExit`).
- `^` after a term is binary XOR, as in the compiler's postfix loop
  (`ParserExprs.cpp`), when the next token can start an expression
  (`isPrimaryExprStart`), is not `.`, and lies in the same statement. XOR is
  outside the subset, so `x^ + 1`, `x^ (1)`, `x^ * 2` and `x^ == 3` are
  syntax errors. Otherwise `^` is a transfer: `f(x^)`, `(x^)`, `x^` at the
  end of a line, and `x^` before `<`, `and` or `or` (#54); before `if`, `in`
  or `is` it is not XOR either, but the model reads none of those forms.
  The compiler continues a statement onto a deeper-indented line, and,
  inside call arguments and subscripts, onto any line, so there `x^` with
  `+ 1` on the next line is XOR. Inside a parenthesized expression or a
  list literal it does not, and `(x^` with `+ 1)` at the statement's column
  fails to parse. The model's lexer ignores line breaks inside brackets, so
  it reads XOR in all of these, and ends the logical line outside them,
  where the indented line is a syntax error: each is a syntax error in the
  model as in the compiler.
- `x^` followed by `.` goes on as a postfix chain, as in the compiler:
  `s^.f`, `s^ .f`, `s^.m(…)`, `s^.copy()`, `s^.r.id` and `s^.r^` read a
  field or call a method of the place `s^` (#66; see the static checker in
  [semantics.md](semantics.md#the-static-checker)). `s^[0]` and `s^(…)` are
  XOR, as above.
- The parser writes the type `unknown`, which is no Mojo type, where the
  program leaves a type implicit, so that a failed inference and a real
  `None` differ (#131). Inference then
  gives `var x = e` the type of `e`, and a literal `[e1, …, en]` the type
  expected where it stands, or else `Array[T, n]` (see
  [Arrays](semantics-lists.md#arrays)). A literal `[e]` of one `Int`
  element where an `Int` is expected is replaced by `e`, or, when `e` is
  made only of literals and operators or the literal is passed `mut`,
  `ref` or left of an operator, has type `Int` (#103, #1582).
  What it cannot find stays `unknown`, and the checker rejects it, after
  the initializer's own error, which comes first (#123). A literal
  with no expected type keeps `unknown` as its own type, which the checker
  replaces with its elements' type, so that the checker tells it from a
  literal that initializes an expected type (#46).
- A value of type `None`, from a call that returns nothing, is a value as
  in the nightly: a variable may hold one, with or without the annotation
  `None`, copy it implicitly, and transfer it, which has no effect, as for
  `Int`; a literal may hold them, as `Array[None, n]`. `print` cannot
  write one (`notPrintable`), and it has no operator methods
  (`missingMethod`) and no `.copy()` (`unknownAttribute`, "'None' has no
  attributes"). The human ruled this on 2026-11-20 (#131). A function
  that returns nothing may return one, `return f()` or `return u` of
  such a variable, as the compiler does; any other value returned there
  is `typeMismatch` (#207). A list literal there is `noMatchingInit`,
  as where it initializes a `None` variable (#438). A value returned from
  an `__init__` is converted to the struct's own type, not to `None`
  (#437): `typeMismatch` when it has another type, `noMatchingInit` for a
  list literal, and otherwise the value is checked as the one that
  initializes the `self` of the struct. `None` written
  as an expression, and parameters and fields of type `None`, are not
  modelled yet (#183): the parser reads `None` as an expression as a name,
  as before. `None` as a type argument, `List[None]`, is such a value
  where the compiler expects a type, which it rejects; the parser reads it
  as `unknown`, which the checker rejects as `invalidType`.
- Simple statements share a line when `;` separates them, as the
  compiler's `stmt_list ::= simple_stmt (";" simple_stmt)* [";"]` reads
  them, and a `;` may end the line (#780): in a block on its own lines,
  on the line of a block's `:`, in a one-line function, and among a
  struct's fields and `pass`. Each statement is recorded at that line,
  for the check of the constructs outside the subset. As in the
  compiler, a `;` where a statement starts, `;;`, a `;` right after a
  block's `:`, `return;`, and a compound statement after a `;` or on the
  line of a block's `:` ("'if' statement must be on its own line") are
  syntax errors, and so is a string literal or an expression joined to a
  field; their first errors are on
  [conformance-parse-rejections.md](conformance-parse-rejections.md#semicolons).
  The compound keywords are those of the compiler's `parseStmt`, `match`
  among them.
- A `;` that starts a line ends the simple statement on the line before,
  as the compiler reads it (#906): the lexer gives it the token
  `lineSemi` with the line's indentation, and changes no indentation for
  that line. The parser takes it as a `;` after that statement when its
  column is greater than the column of the innermost `if`, `def` or
  `struct` around the statement. Neither `while` nor `for` counts.
  Otherwise it is a `;` where a statement starts, a syntax error, as it
  is after a `;` that
  already ended the statement, as a block's first line, and after a
  function's or a struct's docstring. So after a one-line `if`, a deeper
  `; print(2)` joins the `if`'s body, as on the pin, while a deeper plain
  line stays a syntax error, which the compiler's bug of #930 accepts.
- A struct's body may stand on the line of its `:`: fields and `pass`
  that `;` joins (#925); a method there is the compiler's "'def'
  statement must be on its own line". A struct's docstring is a string
  literal alone on the first line of its body, and a field's is one alone
  on the line after the field, when no `;` ends the field; every other
  string literal in a struct's body, joined to anything or alone, is the
  compiler's "bare expressions must not appear within structs" (#939). A
  function's docstring, a string literal alone at the start of its body,
  is no statement either. A function's or a struct's body that holds only
  its docstring is the compiler's "body must not be empty", at the
  docstring's last line, when any token follows it in the file; at the
  end of the file, after which only blank lines, whitespace and comments
  stand, the compiler accepts it, and so does the model, which reads a
  function's body there as `pass` (#980). A later top-level line that
  declares nothing comes first
  ([parse order](conformance-parse-order.md), #1035). A docstring on the line of
  the `:` followed by a deeper line is not the whole body; the compiler
  reads the deeper lines as the body, and the model rejects them (#1007).
  Docstrings at another indentation than the members' are still syntax
  errors (#981). For all four delimiters, see
  [String literals](conformance-parse-docstrings.md#string-literals).
- `List[T]()` is an empty list. `List[T](e1, …, en)` with arguments is
  read as its own expression, which the checker accepts only for one
  argument that is a list or array of `T`, or a range of `Int` for `T = Int` (see
  [Lists](semantics-lists.md#lists)). Its one argument `p^` is read as the
  place `p^`, which the compiler borrows (#103). `List[T](capacity=n)` is outside the
  subset and a syntax error.
- Exit codes are 0 for success, 1 for rejection (`rejected: CLASS in DECL`
  on standard error), 2 for a run-time error (`run-time error: NAME`),
  3 for a syntax error (`syntax error: line N: MESSAGE`) or a program
  [outside the subset](#outside-the-subset) (`outside the subset: line N:
  MESSAGE`, omitting `line N:` during execution), and 4 for an unusable
  command line or file. The conformance
  suite compares 0 to 2, and the printed lines, with the compiler's. It
  cannot compare a syntax error with the compiler's parse error, so the
  rejections the compiler makes while parsing (#54, #68) are pinned by
  `#guard` tests and have no suite program. Their list, with the
  compiler's first errors, is on
  [conformance-parse-rejections.md](conformance-parse-rejections.md).

## Outside the subset

The constructs that the subset excludes, with each one's ruling, are on
[a page of their own](semantics-subset.md#outside-the-subset); the parser
page keeps their names and the model's exit code 3 above.
