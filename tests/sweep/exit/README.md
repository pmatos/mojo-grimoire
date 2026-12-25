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
   - A struct of the program named `Never` is that struct (`ownnever2`,
     `never_own_struct`).
   - `Never` is a type like others where a constant or brackets take one:
     `comptime N = Never`, also as one arm of a condition, `List[Never]`,
     and `f[Never](x)` (`never_const`, `never_chosen`, `never_list*`,
     `never_optional*`). It has the traits `AnyType`, `Movable`,
     `Copyable`, `ImplicitlyCopyable`, `Deinitable`, `RegisterPassable` and
     `TrivialRegisterPassable`, and no other one that was tried (`never_is_*`).
   - A function that raises such a constant or parameter raises nothing
     (`never_member`, `never_raised_param*`, and `never_not_chosen` for the
     other arm).
   - `raise f()`, where `f` never returns, is just the call in a function that
     `raises Never` (`raise_never`, `raise_never_chosen`, `raise_never_all_paths`,
     `raise_never_ends`) and in a `try` that raises nothing else
     (`raise_never_in_try`; with an `Error` beside it `raise_never_in_try_two` has no common
     type). `Never` converts to no error: `raises` and `raises X` make it a
     `typeMismatch` (`raise_never_as_*`).
3. **What stays** (rule 1 of lifetimes) is each variable that holds a value,
   and each temporary, as rule 4 says. So do the values that the callee took or was lent (`movequit*`, `inout`,
   `stringarg`), and what a loop walks (`forloop`, `fortemp`, `formove`).
   - A value with a part moved out is `partiallyDestroyed`, as it is where it
     would die (`part_moved`, `partexit`, `parts_all_moved`), also the `self`
     of a `deinit self` and a `mut` parameter (`deinitpart`, `mutfield`).
   - Of a `self` with fields still to be set, the fields that are set die
     together at the last use of any of them (`init2`, `init3`, `initquit`).
   - Memory from `alloc` stays too: a path that ends with `exit` need not give
     it away, any other path must (`memory_1.cases.json`).

4. **A temporary stays like a variable** that is declared in the block of its
   statement, where the value is made (`temps*`, the programs `t_*`).
   - So `print(T(1).n)` with `exit` later in the block, or in a block inside
     it, leaves `T(1)` alive (`t_field`, `t_nestend`), whatever made it and
     whatever reads it: a constructor, a function, `.copy()`, a method, an
     index, also one of a place that is assigned (`t_late_*`, `t_list_index*`),
     a value that is not used (`t_get`, `t_chaincall`, `t_idx`, `t_disc2`,
     `t_vard`). So do the arguments of the ending call itself
     (`tempnever*`, `tempord`, `t_argend*`). One that is moved into an owner
     dies there as always (`t_owncall`).
   - On a path that does not end, it dies where that path parts from the
     other, in one order with the variables: the last made first
     (`t_ordedge*`, `t_c0two`). Without such a call after it, it dies at once.
   - It stays only in its block. One of a branch, a loop body or a `try` body
     that has ended is dead (`t_inif`, `t_inloop`, `t_tryx`).
   - These are blocks of their own, so their temporaries die once the value is
     known: the right operand of `and` and `or` (`t_andr*`, `t_or1`,
     `t_boolop`), the two values of `a if c else b`, but not its test
     (`t_ternc`, `t_ternd`), the element of a comprehension (`t_compr`), and
     the test of an `elif` (`t_elif*`).
   - The test of an `if` belongs to the block around it (`t_iftest*`), also
     when that block is an `else:` with this `if` alone (`t_elifD`), which is
     so not the same as `elif`.
   - The test of a `while` belongs to each turn of the loop. An `exit` in the
     body keeps it, and one after the loop does not (`t_whbody*`, `t_whtest`).
     What a `for` walks is made before the loop (`t_forrange*`).
   - The manager of a `with` and its temporaries belong to the block around
     the `with` (`t_with_exit`).

`abort` (`std.os`) has the type `Never` too. It ends the program by a signal
and writes the place of the call in the source file, so it is not recorded.

## Status

The model has the rule, but for these, in `behind.json`: the manager of a
`with` that ended before the call (`t_with_exit`), `tempord`, where an `Int` is
`Intable`, the function `exit` as a value (`funval`), a call of a constant that is
`Optional[Never]` (`never_optional_const`), and `raise f()` in a `try`
(`raise_never_in_try`). `temps_random` has 44
of the runs of random programs; the names are `rFILE_FUNCTION_ARGUMENT`.
`lifetimes/` has the numbers for the variables.
