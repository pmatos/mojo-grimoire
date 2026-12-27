# List locals

The first step of #36 proved the fragment of list locals sound. That
fragment is now its first version, `ListFunctions.v1`: `ListFunctions`
has since been widened to `ListFunctions.v2`
([reading and changing list elements](list-elements.md)), and
`soundListFunctions` is `soundListFunctionsV2`,
[under the conditions of the main theorems](covered-programs.md). Every program of the first version is one of
`ListFunctions` (`ListFunctions.v1.included`), so `soundListFunctions`
covers it. `runOpFunctions` proves soundness, at every fuel and stack
depth, for a wider fragment that contains the first version
(`ListFunctions.v1.ops`). The first version contains every program of
[scalar functions](scalar-functions.md) (`ScalarFunctions.lists`), so
`soundScalarFunctions` and `soundScalarMain` follow in the same way. The
plan of #36's later steps is on the issue.

## The fragment

`ListFunctions.v1` admits the programs of scalar functions, whose
functions may also declare locals of type `List[Int]` and `List[Bool]`
(`listFun`, `listStmt`). Such a declaration has a value:
- a literal of the declared type, of scalar elements, such as
  `var xs: List[Int] = [x, f(x), 3]`;
- or the empty list, `List[u]()` or `[]`.

A list local is read only through the standard library's `len`, as
`len(xs)`, which may stand anywhere a scalar expression goes.

The first version restricts uses of a list variable. It excludes a list:
- printed, `print(xs)`;
- compared, `xs == ys`;
- tested, as in `if xs:`;
- passed to a function.

So the fragment keeps a list variable out of every other position. A
function's list variables are the names its list declarations declare
(`listNamesBlock`). No parameter or scalar declaration has such a name,
and an expression names one only as the one argument of the standard
library's `len` (`avoids`).

A program may declare a function named `len`. Its calls of `len` then run
that function, so they take no list variable: `avoids` allows one only
when the program declares no `len`.

The program may also declare structs, as a program of scalar functions
may since the first step of #34 ([structs](structs.md)): none declares a
destructor, elaboration leaves each as it is, and no call in a function
body runs code of a struct (`blockFree`). The elements of a list literal
are held to the same rule (`listInit`, `callsFree`), and the proofs pass
the fact on as the scalar ones do. So `ListFunctions.v1` admits every
program that `ScalarFunctions` admits.

The element types are `Int` and `Bool` for this step. A list of lists, an
array and a list of structs come in later steps of #36.

## Values and cells

A local now holds a scalar or a list of scalars (`LocalValue`), and the
cell of every variable of the frame holds a blank or such a value
(`ScalarCell`, whose type is a `LocalTy`). The cell of a parameter the
function does not own still holds a whole value of its type, and a list local is always
owned in this fragment. The shared frame also supports
[borrowing a list](list-passing.md) through a parameter. A list value:
- is never empty, so a cleanup that skips an empty slot destroys it;
- leaves `uninit` when it is taken out;
- is destroyed by destroying its elements, each a scalar, so its
  destruction changes nothing but may run out of fuel or stack
  (`destroyLocal`).

So the function-exit cleanup and the cleanup at `return` destroy list
locals as they destroy scalar ones (`CleanupBindings`, `cleanupRoot`).

The checker's state of a function with list variables `L` gives each
variable its access and a type (`LocalVars`, `ScalarVars`):
- a scalar when `L` does not name the variable;
- a list of scalars when it does.

A variable that an expression reads as a value is therefore a scalar, and
a list variable is read only through `len` and an element `xs[i]`. The
expression lemmas take the list variables and the fact that the expression
uses them only so (`opListUses`).

## Declaring a list

The checker checks the literal as the initializer of `List[u]`
(`checkedListLiteral`, `checkedListDecl`):
- each element as an owned argument of the type `u`, which is a scalar
  argument of the scalar fragment (`scalarArguments`);
- then each place it reads, once again after every element is evaluated
  (`recheckLocsReads`).

Success types every element at `u`, and the state changes only in the
changes it records. The declaration adds the list, initialized, to the
variables.

The interpreter runs the literal as follows (`operandsScalar`,
`evalListLiteral`):
- it evaluates the elements left to right, each from the machine the one
  before it leaves;
- an element that is a variable is located, not read;
- once every element is evaluated, it reads them all, which changes
  nothing.

So in `[x, bump(x), x]`, with `bump` taking `x` `mut`, both `x` are
read after `bump` wrote it, as the compiler reads them. A call among the
elements may overwrite only the scalars of variables passed `mut`, never
a list cell, so every earlier element stays an operand of its type. The
list is put in a new cell past every cell the elements leave
(`execDecl`, `RunsStmt.declare`, which scalar declarations share).

## `len` of a list

The checker reads the variable by reference, which needs it initialized
where it validates ownership, and a list fits `len`
(`listVarReads`, `lenListReads`). An argument of `len` that is no list
variable is checked as before (`lenAnyOperand`). The typing records the
call (`ScalarTypedAs.lenList`).

The interpreter locates the variable and reads the list in its cell
without its elements (`readListRoot`, `lenArg_list`). The call gives the
list's length and changes nothing. `evalCall_len` takes any argument whose
evaluation reads a value that has a length (`lenOf`), and states that the
call gives that length: `1` of the scalar fragment's `Int`, and the number
of elements of a list. `ScalarEvaluation.len` gives the call its type.

## Elaboration

A list of `Int`s or `Bool`s needs no destruction (`needsDrop`), so a list
declaration owns no slot that a drop destroys (`declared_struct_source`).
A literal of scalar elements makes no call that returns a reference, so
it gets no temporary (`tempExpr_listLiteral`), and keeps its elements
(`elabExpr_listLiteral`). Elaborating a source program of the
fragment therefore changes nothing (`elabFun_struct`, `elabProgram_struct_source`), and the
interpreter's own destruction, at function exit and at `return`, is the
only destruction of a list.

## Tests

`MojoGrimoireTest/Soundness/ListLocals.lean` checks ten programs. Each
parses into the fragment, is source syntax, is accepted and elaborates to
itself. Their output matches the reference compiler's:
- lists of both element types, and empty lists, written `List[u]()` or `[]`;
- elements that call a function taking an earlier element `mut`;
- list locals in a branch, a loop and a recursive function;
- a declared function named `len` beside a list local;
- a struct declaration beside a list local.

The tests pin three rejections, which the compiler makes too:
- an element of another type (`noMatchingInit`);
- an uninitialized element (`uninitializedUse`);
- a list variable passed to a declared `len` of an `Int` (`typeMismatch`).

They also pin two exclusions from the fragment: `print(xs)`, and a list
variable passed to a declared `len`.

## Element reads in the shared proof

The shared internal fragment admits `xs[i]` anywhere a scalar expression
goes, including in an index of another read and in the elements of a list
literal. `opListUses` identifies list locals by name and excludes passing
an element to a `mut` parameter. `runOpFunctions` proves soundness for
that grammar. The first version, `ListFunctions.v1`, keeps its definition.

The proof uses these facts:
- A run described by `Executes` or `RunsAs` may stop at an index out of
  bounds, as it may for lack of fuel. `Allowed` already permits that
  outcome.
- The run side, `ListIndex`: locating an element (`elemRef`) gives a part
  of the variable's cell that holds a scalar of the elements' type, or
  stops at an index out of bounds. Only the index can overwrite a cell,
  and it overwrites only scalars, so the list is the one the variable
  held (`OverwritesAt.list`). `elemRuns` covers the value, operand and
  result forms of evaluation. An operand located at a list element keeps
  its type while a later scalar operand runs.
- The check side, `ListIndexCheck`, through the lemmas of
  `Check/ElementRead.lean` (ADR-2026-12-04-1042):
  - an element has the type of the list's elements;
  - reading it needs the whole list initialized;
  - in the type and flow phases, with not every check on, checking its
    indices is checking `i` as an `Int` index of a list;
  - when index checking preserves the frame, a missing list variable
    cannot become valid by checking the index.
  `checkedListElement` produces the corresponding `ScalarTypedAs.elem`
  derivation.
- A negative constant index is rejected only by the instantiation
  phase, so the proof does not rely on that rejection. A run that reaches
  one stops at an index out of bounds.
- `ListIndexElab`: an element of a place gets no destruction when its
  place and its index get none.

## Changes to list locals in the shared proof

The shared internal fragment also changes its list locals. `opStmt`
admits a list declared without a value (`opBlankListDecl`), the
assignment of a list literal of scalar elements to a whole list local
(`opListLiteralValue`), `xs[i] = e`, an `xs.append(e)` statement, and
`xs.pop()` or `xs.pop(i)` as a statement or as the whole initializer or
assigned value of a scalar variable (`opListPop`, `opListMutation`).
`runOpFunctions` proves soundness for that grammar. The first version,
`ListFunctions.v1`, keeps its definition, and `soundListFunctionsV2`
proves `ListFunctions.v2`, which `ListFunctions` now is, sound through
`runOpFunctions`
([reading and changing list elements](list-elements.md)).

The proof uses these facts:
- `Overwrites`, which says what evaluating an operand may change, stays
  about scalars only. A list change is described instead by `Confined`:
  it writes the cell of its own list local, and its operands write only
  the scalars they already could (`ListStore`, `ListMethodFrame`).
- `xs[i] = e` evaluates and bounds-checks the index before the value,
  and then replaces the element at that fixed index, even when the value
  changes a scalar the index read (`RunsStmt.assignElem`,
  `ListElementWrite`). The compiler does the same: the test
  `MojoGrimoireTest/Soundness/ListMutationRuns.lean` prints `101 2 44 20`
  on the model and on the reference compiler.
- An `Int` literal that `append` or `xs[i] = e` stores is stored as an
  `Int` (`Value.narrow`), so every element of the list keeps its type.
- `append` and `pop` borrow the list local mutably and take scalar
  operands; `pop` of an empty list, or `pop(i)` out of bounds, stops the
  run as an index out of bounds does (`popLastRoot` and `popIndexRoot`
  in `ListStore`, used by `ListMethodFrame`).
- The check side reaches the checker through the lemmas of
  `Check/ListElementWrite.lean` and `Check/ListMethods.lean`
  (ADR-2026-12-04-1042). An accepted assignment of a whole local, of a
  scalar or of a list, shares one argument (`assignedRootSource`).
- Elaboration keeps every new statement as it is: `ListLocalTypes`
  carries the fact that each list local's type is a list of scalars
  through every statement, branch and loop body, so a list method's
  signature has no origin and its result needs no destruction
  (`ListValueElab`).
