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
([below](#outside-the-subset)). These choices hold:

- A struct's conformances give its copying: `ImplicitlyCopyable` implicit,
  and so `TrivialRegisterPassable`, which implies it on the pinned
  nightly (#164); `Copyable` explicit; and otherwise none.
  `TrivialRegisterPassable` also makes the struct used by value, as `Int`
  is (`byValueIn`, `StructDecl.registerPassable`): a transfer `p^` of it
  has no effect, also before a field or a method, and a `read` argument or
  receiver is a copy, so it never clashes with another argument (#217). Its
  rules on the declaration, fields that are themselves register-passable
  and no `__deinit__`, are not modelled yet; they wait for the class
  `traitConformance` that the human chose on 2026-11-21 (#217).
  Other conformances, `raises` and the decorator `@fieldwise_init` aside,
  are read and ignored.
- `imm` is the immutable convention, which the checker calls `read`, as
  is a parameter with no convention; `var` is owned; `self` may omit its
  type. As in the compiler, `read` where a parameter starts, `imm` with no
  name after it, and `owned xs: T` are syntax errors, and `imm`, `read` and
  `owned` are names elsewhere (#68). A parameter named `_` under any
  convention is also a syntax error (#406).
- An expression on a line of its own is an expression statement; when it
  starts with unary `-` or `not`, the full expression is read as that
  statement. `p += e`, `-=` and `*=` are `p = p op e`, or, when `p` is a
  struct, a call of its `__iadd__`, `__isub__` or `__imul__`, as inference
  decides ([semantics-operators.md](semantics-operators.md), #191);
  `print(...)` on a line of its own is the print statement, or, as
  inference decides, a call of a variable named `print`, or of a function or
  a struct of the program of that name when no such variable is in scope
  (#244); `_ = e` is the discard statement, which the compiler checks by
  reference (`checkExprAs` with `asRef`), so that a place and a call that
  returns a reference are neither copied nor moved, and whose `p^` it checks
  as a transfer but does not move (#250); docstrings are skipped. Inside a
  struct's methods, `Self` is the struct, also as the constructor `Self(…)`;
  not yet as a field's type (#203). Before that, each name in a type that a
  variable or a parameter in scope hides is marked, and the checker rejects
  it as `valueAsType`
  ([conformance-classes.md](conformance-classes-types.md#types-that-a-variable-hides),
  #193).
- A function, a method, an initializer or a destructor declared with
  `fn`, also after a decorator, and `fn` where a statement or an
  expression starts or as the name of a `var` or `ref` declaration, is a
  syntax error, "`fn` has been removed; use `def` instead", at its line,
  with exit 3: the compiler removed `fn` and fails to parse it (#434).
  Where `fn` starts a declaration with a name, or stands where an
  expression is expected, its first error is "'fn' has been removed; use
  'def' instead"; where a statement starts with `fn` and no name follows,
  as `fn()` or `fn` alone, it is "expected function name", at the same
  line. The human ruled on 2026-12-02 that such a program exits
  3. It is a syntax error, not a construct
  [outside the subset](#outside-the-subset): that list holds temporary
  exclusions of what the compiler accepts, while the compiler rejects
  `fn`, as it rejects `read` before a parameter
  ([conformance-parse-rejections.md](conformance-parse-rejections.md)). A
  method may still be named `fn`, as any keyword (#278).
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
  parameter with the value it holds. A free function named `__init__`,
  `__deinit__` or `__del__` is a `notAMethod`, where the compiler reports
  that it must be a method. A `main` with an `out` parameter, or any
  shape but no parameters and no result, is `noMain`, whose class the
  compiler's messages for `main` do not map. A free function's `out`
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
  made only of literals and operators or the literal is passed `mut` or
  `ref`, gets the type `Int` (#103).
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
- `List[T]()` is an empty list. `List[T](e1, …, en)` with arguments is
  read as its own expression, which the checker accepts only for one
  argument that is a list or an array of `T`, or a call of `range` (see
  [Lists](semantics-lists.md#lists)). Its one argument `p^` is read as the
  place `p^`, which the compiler borrows (#103). `List[T](capacity=n)` is outside the
  subset and a syntax error.
- The exit code says how a run ended: 0 finished, 1 rejected
  (`rejected: CLASS in DECL` on standard error), 2 a run-time error
  (`run-time error: NAME`), 3 a syntax error (`syntax error: line N:
  MESSAGE`) or a program outside the subset (`outside the subset: line N:
  MESSAGE`, [below](#outside-the-subset)), 4 a command line or file that
  cannot be used. The conformance
  suite compares 0 to 2, and the printed lines, with the compiler's. It
  cannot compare a syntax error with the compiler's parse error, so the
  rejections the compiler makes while parsing (#54, #68) are pinned by
  `#guard` tests and have no suite program. Their list, with the
  compiler's first errors, is on
  [conformance-parse-rejections.md](conformance-parse-rejections.md).

## Outside the subset

A program outside the subset ends with exit 3, never with a checker error
class: a class claims that Mojo rejects the program, and the compiler may
accept it. The human ruled this on 2026-11-20. What the parser cannot read
is a syntax error, as above. The parser reads the excluded constructs
below, and `MojoGrimoire.Parse.Subset` finds them (#180). Each one needs
only the syntax and the names in scope, so the check runs on the parsed program
before inference, which rewrites `p += e` and a `print` statement that
is a call into other forms. The program is outside the subset wherever the
construct stands, whatever other error it has; a syntax error anywhere
comes first. The driver prints `outside the subset: line N: MESSAGE` on
standard error and exits with 3. `N` is the line where the statement that
holds the first construct in the order of the file starts, or for an
overload the line of the `def` that repeats the name, and `MESSAGE`
names the construct: `` a string literal outside `print` ``,
`` a call of `range` outside `List[T](...)` ``, `` a `break` statement ``,
`` a `continue` statement ``, `` the function `f` used as a value ``,
`` an overloaded function `f` `` or `` an overloaded method `S.m` ``.

The excluded constructs, each temporary:

- A string literal anywhere but as an argument of a call of the standard
  library's `print`, a statement or a value, such as `P("a")` (#175),
  `len("a")`, `xs["a"]` or `List[Int](range(u + "a"))`. The Phase 1 subset
  that the human approved
  ([process.md](process.md#phase-1-the-core-calculus-in-lean)) has no
  string type, and `print` alone takes string literals
  ([semantics.md](semantics.md#the-static-checker)). A variable or a
  parameter named `print`, or a function or a struct of the program of
  that name, makes a `print` call a call of it, so its string literals are
  outside the subset too (#244). Covering them is #238.
- A call of the standard library's `range` anywhere but as the one
  argument of `List[T](…)`, such as `var r = range(3)`, `len(range(3))`
  or `List[Int](range(p.x + range(2)))`: the human ruled on 2026-11-19
  that the model takes `range` only there (#121). A variable or a parameter in scope, or
  a struct or a function of the program, named `range` hides it, as in a
  call (#176). A destructor's body has `self` alone in scope, as in the
  checker. Covering a range as a value is #239.
- The statements `break` and `continue`, wherever they stand: in a loop,
  in a block on the line of its `:`, or outside any loop, which the
  compiler rejects after parsing ("'break' is not inside a loop"). The
  human ruled on 2026-11-22 (#268) that they are excluded now and
  supported after #96's flow parts, so that the flow checks across loop
  exits are written once. The parser reads each as a call of a callee of
  its name, which no function or struct of a program has. As names, both are keywords: a
  variable, a parameter, a function or a field named `break` or
  `continue` is a syntax error, as the compiler fails to parse it
  ([conformance-parse-rejections.md](conformance-parse-rejections.md)). A
  method's name in a struct and the name after `.` may be either word, or
  any other keyword, as in the compiler (#278). Supporting the two
  statements is #276.
- A function of the program used as a value: any use but a call of it, such as `var x = f`, `print(f)`, `[f, f]`, `f == f`,
  `g(f)`, `return f`, or `f.x`, since the function is no place. An assignment target, `f = 5` or `f += 1`, is
  `immutablePlace` (#431); a subscript of it, `f[0] = 1`, stays outside,
  where the pin says `immutablePlace`. A variable or parameter of its
  name hides it for the rest of its block, and a field or method of its
  name is no use of it. Names of the standard library, structs and methods
  are not covered. The human
  ruled 2026-11-30 (#197) that functions as values exit 3 for now
  (#409), pending #418.
- Two functions, or two methods of one struct, initializers included, of
  one name that the compiler takes as overloads, by the same ruling
  (#408); supporting them is #417. The compiler takes two declarations of one
  name as overloads unless their parameters, but `out` ones, match in
  order, in type, with `Self` as its struct, and in the kind of their
  convention: `imm` and `mut` are one kind, `var` and `deinit` another,
  and `ref` a third. The names of the parameters and the results are not
  compared, so `def f(a: Int) -> Int` and `def f(b: Int) -> Bool` match.
  A match is a redefinition ("redefinition of function 'f' with identical
  signature", "cannot overload on return type", "cannot overload on
  argument conventions"), and the name keeps the checker's `duplicate`,
  the class the human ruled for those messages on 2026-12-02 (#319). A free `main` takes no overloads, nor a
  destructor (`__deinit__` or `__del__`, which takes `deinit self` or
  `var self` alone),
  a name that is also a struct's, a field's of the method's struct, or a
  method of a struct declared twice, nor declarations of which one the
  compiler rejects alone: a parameter name repeated; a parameter or result
  type that is not one of the program, such as `Self` outside a struct,
  `List[None]` or a function; a `deinit` parameter outside a method or not
  of its struct's type; an `out self` outside `__init__` that declares a
  result, has no parameter after it, or has one that is not of the
  struct's type; a method whose first parameter
  is not its `self`, or an `__init__` without `out self`; an origin that
  names no parameter passed as a location; an operator method of the
  wrong number of operands. The compiler rejects those for other reasons,
  and the checker keeps its class. Two `out` parameters, or one beside a
  result, are no declarations of this list: the parser rejects them, as
  the compiler fails to parse them (#448). Where
  the other parameters match, an `out` parameter is compared as a result,
  by rules the probes have not settled: `def f() -> S` and
  `def f(out r: S)` are overloads, `def m(self) -> Int` and
  `def m(self, out r: Int)` are not. Such a name keeps the checker's error
  until a ruling settles it (#417). A second `__init__` of one signature
  replaces the first in the parser, so the model runs it where the
  compiler rejects it (#419). A second destructor, under either name, is
  `duplicate`: the parser keeps every declaration in source order, and the
  checker reports the redefinition where the compiler resolves the
  struct (#364). A destructor's parameter may have any name in the
  compiler; the model records it as `self`, as it does a method's
  receiver, so a body that names it otherwise is rejected, a limitation
  the method's receiver has too (#364). A destructor is declared `deinit
  self` or `var self`; the compiler accepts either, warns that `__del__`
  is deprecated, which the model does not record, and crashes when a
  value of a struct whose destructor takes `var self` is destroyed, so
  the model runs it as the fixed compiler would and no suite program
  instantiates such a struct (#364).
- An `__init__` of a `@fieldwise_init` struct is compared with the
  initializer that the compiler synthesizes, by a rule of its own (#449).
  One that takes, after `out self`, one parameter per field, of the
  field's type in order, each `imm` or `var`, is "'S' has an explicitly
  declared fieldwise initializer", and the checker rejects it as
  `duplicate` when it resolves the struct (`repeatsFieldwise`); so is one
  whose parameters are each `imm` or `mut` with every field an `Int`, a
  `Bool` or `None`, on which the pin crashes (D-0016). Any other is an
  overload of the synthesized one, which the compiler accepts, such as
  `x: Bool`, `ref x: Int`, or `var x: Int, mut y: Bool`. It is not
  excluded yet: the parser keeps the explicit `__init__` alone, so the
  model calls it where the compiler may pick the synthesized one, or
  rejects a call that only the synthesized one fits (#417).

Constructs that the checker still rejects with a class where the compiler
accepts them, and that no ruling puts outside the subset, are not
excluded: they wait for the human's ruling. The type `String` and the
standard-library calls that the model lacks are #243; the others are
#183, #198 and #222.

The suite cannot compare exit 3, so it holds no program with one of
these constructs. The human ruled on 2026-11-21 (#180) that the four suite
programs that held one leave the suite, and `#guard` tests in
`MojoGrimoireTest.Parse.Subset` pin their exit 3, line and message:
`rejected/range_string_argument` and `rejected/range_of_range`, which the
compiler rejects as `noMatchingInit`, and
`rejected/no_matching_method_index_string` and
`rejected/no_matching_method_pop_string`, as `noMatchingMethod`. #238 and
#239 list them, so that covering the construct brings them back.

Every exclusion is temporary. The goal is a model of the whole of Mojo, so
each excluded construct is future work, not a boundary of the design. Only
the human adds a construct to the excluded list. An agent never excludes a
construct to make a disagreement with the compiler go away, because the
suite cannot compare exit 3 and would hide it.
