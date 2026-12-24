# Feature: `exit` and the type `Never`

A part of the feature *low-level library functions* (#1906) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). When
values die around a call that never returns is rule 1 of
[lifetimes](../lifetimes/README.md). This folder has what such a call is, how
it ends a program, and a few cases of that rule that are not there.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **`exit(code)`** (`std.sys`, or `std.sys.terminate`) ends the program at
   once. What was printed before stays printed, also a line without its end
   (`printend`, `stdlibflush`).
   - The program reports the last eight bits of the code: 0 and 256 end it as
     a program that finished, 257 as 1, -1 as 255 (`none`, `code_*`).
   - It has two overloads: no argument, which is the code 0, and `code`, a
     value of a type that is `Intable`, which `Int(code)` converts: a number,
     a `Bool`, or a struct with `__int__` that says so (`float`, `bool`,
     `intable`). Anything else fits neither, `noMatchingInit` (`text`,
     `list`, `struct`, `none_value`, `two`, `keyword_wrong`).
   - No `finally` runs and no handler catches it (`finally`, `raisesexit`).
     An error while the argument is made comes first (`exitraise`).
   - It is a name like any other: it needs its import (`not_imported`), and a
     function or a variable of the program may take it (`own_function`,
     `local_variable`), but not beside the import (`shadow`).
2. **`Never`** is the type of a call that does not return. It has no values.
   - A function declared `-> Never` must not reach its end (`neverret`,
     `missingReturn`) nor a bare `return` (`neverbare`, `typeMismatch`). It
     may raise, loop without end, or end in another such call, which it may
     also return (`neverraise`, `neverloop`, `retexit`).
   - Nothing after such a call runs, so a function that ends in one needs no
     `return` (`value`, `withret`, `whiletrue`). Names and types there are
     checked all the same (`after`, `dead2`), but not whether a variable has a
     value (`afteruse`).
   - `Never` converts to no other type: `var x: Int = exit(1)` is
     `typeMismatch` (`typed`, `returned`, `argument`, `conditional`), and it
     cannot be printed or tested (`printed`, `ifexit`, `and_operand`). A
     variable, a parameter or an element of the type `Never` is fine
     (`untyped`, `nevervar`, `neverparam`, `neverlist`).
   - What counts is the declared result, of a function, a method, a
     requirement of a trait or the type of a function value (`never`,
     `method`, `trait`, `fnval`, `fnvalret`).
   - A struct of the program named `Never` is that struct (`ownnever2`).
3. **What stays** (rule 1 of lifetimes). An argument is no exception: a
   temporary that the call reads from stays too, although an ordinary call
   that reads a number out of it destroys it first (`tempnever*`, `tempord`).
   So do the values that the callee took or was lent (`movequit*`, `inout`,
   `stringarg`), and what a loop walks (`forloop`, `fortemp`, `formove`).
   - A value with a part moved out is `partiallyDestroyed`, as it is where it
     would die (`part_moved`, `partexit`, `parts_all_moved`), also the `self`
     of a `deinit self` and a `mut` parameter (`deinitpart`, `mutfield`).
   - Of a `self` with fields still to be set, the fields that are set die
     together at the last use of any of them (`init2`, `init3`, `initquit`).
   - Memory from `alloc` stays too: a path that ends with `exit` need not give
     it away, any other path must (`memory_1.cases.json`).

`abort` (`std.os`) has the type `Never` too. It ends the program by a signal
and writes the place of the call in the source file, so it is not recorded.

## Status

The model has the rule, but for these, in `behind.json`: a temporary of the
arguments, which it treats as before an ordinary call; `tempord`, where an
`Int` is `Intable`; and the function `exit` as a value (`funval`).
`lifetimes/` has the numbers of the random programs that the rule was tested
on.
