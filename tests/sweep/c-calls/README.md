# Feature: calls of C functions

A feature of the rule loop (#1907)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): how
a program calls a C function with `external_call`, the names of C's types,
and functions declared `abi("C")`, which C can call. The folder
[c-functions](../c-functions/README.md) has the other half: what each C
function does. It combines with settled rules: a call with a variable number
of `read` arguments, as `print` has, copies, deaths
([destruction](../destruction/README.md), #1592), pointers
([pointers](../pointers/README.md), #1822) and function values.

## Rule

1. **The names.** `external_call`, `c_int` and the other C types must be
   imported from `std.ffi`, `unknownVariable` otherwise (`noimp`,
   `noimp_cint`). `c_int` is `Int32` itself, in types, operators and prints
   (`cint_ops`, `cint_param`), and does not convert to `Int` (`cint_mixed`).
   So are `c_short`, `c_ushort`, `c_uint`, `c_uchar`, `c_size_t` (`UInt`),
   `c_ssize_t` (`Int`), `c_pid_t` (`Int32`), `c_float` and `c_double` other
   names (`same_*`). `c_char`, `c_long`, `c_ulong`, `c_long_long` and
   `c_ulong_long` are types of their own, though they have the width of a
   number type of Mojo (`clong_mixed`, `own_*`). An imported name is a
   constant: assigning to it is `immutablePlace`, a declaration of the file
   with its name a `duplicate`, and a local variable may have it (`name_*`).
   - A `c_long` has the values and the operations of an `Int64`, and does not
     convert to it or back: `typeMismatch`. Two overloads may take one each.
   - Once the program is checked, `c_long` is `Int64`. So `T == Int64` in a
     `comptime if`, `T.dtype`, the name that `reflect` gives, `repr`, `hash`
     and the kind that a C function takes do not tell the two apart.
2. **The call.** `external_call[NAME, R](arguments)`.
   - `NAME` is a `StaticString` known when compiling: a literal, a
     constant, a `String` constant or a parameter (`callee_const`,
     `callee_str`, `callee_static`). A variable is `valueAsType`, a number
     `typeMismatch` (`callee_var`, `callee_int`).
   - `R` is the type of the result. It cannot be left out, or
     `arityMismatch` (`none_def`, `infer_ret`), and must be a type that fits
     in registers, or `typeMismatch`: not `String`, nor a struct without
     `TrivialRegisterPassable`, nor `None` (`ret_string`, `ret_struct_mem`,
     `none_none`). It is `NoneType` for a C function that gives nothing
     (`none`, `none_var`), which prints `None` and is another type than
     `None`: a function that returns nothing cannot `return` it
     (`result_none_*`, [none-type](../none-type/README.md)). A third type in the brackets changes nothing
     (`third_type`).
   - An argument may have any type but `String`, which fails a constraint:
     `violatedConstraint` (`arg_string`, `arg_strlit`). It is borrowed, as an
     argument of `print` is: no copy, a `Movable` value stays where it is
     (`moveonly`), a temporary dies after the call (`keep_temp`), a variable
     at its last use too (`keep_order`). There are no keywords (`kw`).
     - This holds for a number too, unlike for a function of the program, which is done with an
       `Int` once it has it (`fa_value`, `fa_abi_function`). So the owner of a place lives until the C function
       returns: of a field, an element, what an `Optional` holds, what a pointer or a `ref` names, or
       what a call gives as a reference (`fa_field`, `fa_item`, `fa_optional`, `fa_pointer`, `fa_reference`,
       `fa_method_place`, `fa_temporary`). Two owners die in the reverse order of their
       declarations (`fa_two_owners`).
     - A new value keeps nothing alive: `p.fd + 0`, `Int32(p.fd)`, `p.fd.copy()`, `p.number()`, a
       conditional of two fields (`fa_sum`, `fa_made`, `fa_copied`, `fa_method_value`, `fa_choice`). Its
       owner dies before the call, and one of another argument after it (`fa_mixed*`).
   - An `Int` literal is an `Int`, and a float literal a `Float64`
     (`kinds_arg_same_*`).
   - The program need not say `raises`, and the result may be ignored
     (`unused`, `raise_ctx`).
   - Without a call, `external_call[NAME, R]` is a function that takes
     nothing, since only a call says what a C function takes. A variable may
     hold it, and any argument for the variable is `arityMismatch`
     (`value`, `val_fval_*`).
3. **Pointers in a call.** A pointer argument is an access of what it points
   to, so `f(p, p)` is `argumentExclusivity`, as `print(p, p)` is (`pp`,
   `pp_two`, `pp_x`), and not when both only read, or both are numbers
   (`pp_imm`, `pp_int`). A number is borrowed too, so a pointer that can change
   `x` may not stand beside `x` itself, but beside `Int(x)` (`pp_x`, `val_pp*`). It keeps its target alive for the call. An address
   as an `Int` keeps nothing alive.
   - `s.as_c_string_span()` gives the text of a variable `s` with a zero
     byte after it, and changes `s` to do so. So `s` must be a variable that
     may change: `immutablePlace` for `String("a").as_c_string_span()` and
     for a `read` parameter (`cstr_rvalue`, `cstr_let`), though a literal
     has the method (`cstr_lit`). A later change of `s`, a second
     `as_c_string_span()` included, ends the first one:
     `invalidatedReference` (`cstr_change`, `pp_str`).
4. **One signature per C function.** Every call of the same C function in
   the program must pass the same *kinds*, in number and order, and take the
   same kind of result, or the program is rejected with "existing function
   with conflicting signature": `conflictingSignature` (`two_sigs_*`,
   `sig_*`). The kinds, each different from the others (`kinds_arg_*`,
   `kinds_ret_*`):

   | Kind | Types |
   | --- | --- |
   | a word | `Int`, `UInt`, `Int64`, `UInt64`, `Optional` of a pointer |
   | 32 bits | `Int32`, `UInt32` |
   | 16 bits, 8 bits | `Int16`, `UInt16`, `Int8` and `UInt8` are four kinds (`narrow_*`) |
   | truth | `Bool` |
   | floats | `Float64` and `Float32` are two kinds |
   | an address | any pointer, `CStringSpan`, a function |
   | nothing | `None` as an argument, `NoneType` as a result |

   A struct, a tuple, an array and an `Optional` pass their bytes, one kind
   for every eight, whatever the fields in them are. The bytes that fill a
   value up to its size count too.
   - Eight bytes are a word. So `(Int32, Int32)` is one word, and `(Int, Bool)`
     and `Optional[Int]` are two, the same as two `Int` arguments
     (`agg_half*`, `agg_quarter4`, `agg_int_bool*`, `agg_struct_pair`,
     `arg_struct`). A pointer in a struct is a word and no address
     (`reg_pt_*`).
   - Eight bytes of floats alone are a `Float64`, and four such bytes at the
     end a `Float32`: `(Float32, Float32)` is the kind of a `Float64`, and a
     float beside an integer is a word (`agg_int_float`, `reg_f*`, `reg_dfpad_*`).
   - What is left at the end counts with its size: five bytes or more are a
     word, three or four are 32 bits, and one byte or two are of a
     kind that no number has (`reg_tail*`, `reg_b*`, `agg_true`, `agg_int8`,
     `agg_quarter1`).
   - More than 16 bytes cross in memory, which is a kind of its own for each
     type (`agg_long`, `reg_mem_*`, with the message "existing function with
     conflicting attributes").
   - Six registers take words and addresses, and eight others floats. A
     value of the kinds above that no longer fits as a whole in what the
     arguments before it leave crosses in memory too: after five `Int`,
     `(6, 7)` differs from `6, 7`, and after four it does not (`reg_six*`,
     `reg_seven*`, `reg_f8`, `reg_f9*`). A result that crosses in memory
     takes the first register (`reg_ret_mem_arg`).
   - A result has the kinds of its bytes in the same way: two `Int32` and one
     `Int` give the same bits (`agg_ret_*`, `reg_ret_*`, `reg_f64ret`).
   - Only calls that can run count: not those of a function that nothing
     calls, nor in a branch that a constant condition rules out, `while
     False` and code after `return` included, even if the constant is in a
     variable (`sig_dead`, `reach_*`, `dead_*`). A destructor and a handler
     count (`dead_deinit`, `dead_try`), also the destructor of a value that nothing uses (`unused_made_by_raising`).
   - The value of an `Int` or a `Bool` in a variable is known through
     arithmetic, comparisons and other variables, after an `if` whose branches
     agree on it, and in a loop that does not change it. A handler never runs
     when its `try` raises nothing, and a function in a variable that nothing
     reads is not called (`nr_*`).
   - A function that the program exports is not one to call by name: a call
     that can run of a C function whose name is the symbol of an exported
     function is `conflictingSignature`, even if the kinds agree or nothing
     calls the exported one (`export_*`). An exported function is compiled
     whether or not `main` reaches it (`export_comptime_*`).
   - The library calls C functions too, and those count: a call that differs
     from the library's is rejected (`by_*_other`, `lib_*`, `c_read_open`) and
     one that agrees with it is accepted (`by_*`, `noprint_*`). An `address`
     here is a pointer, and not an `Optional` of one, which counts as an `Int`:
     | what the program uses | what the library calls |
     | --- | --- |
     | `print` | `write(c_int, address, Int) -> Int`, `close(c_int) -> c_int`, `dup(c_int) -> c_int`, `fdopen(c_int, address) -> Int`, `fflush(Int) -> c_int`, `fclose(Int) -> c_int` |
     | what follows, but for the clocks | those of `print`, and for files and directories `strerror(c_int) -> address` |
     | `getenv`, `setenv` | `getenv(address) -> Int`, `setenv(address, address, c_int) -> c_int` |
     | `sleep`, the clocks | `nanosleep(address, Int) -> c_int`, `clock_gettime(c_int, address) -> c_int` |
     | `cwd`, `input` | `getcwd(address, Int) -> Int`, `getdelim(address, address, c_int, Int) -> Int` |
     | `open` | `open(address, c_int) -> c_int` with `num_fixed_args=2`, `__xstat`, `__lxstat(c_int, address, address) -> c_int`, `mkdir(address, Int) -> c_int` |
     | reading, `seek` | `read(c_int, address, Int) -> Int`, `lseek(c_int, Int, Int) -> Int` |
     | `remove`, `mkdir`, `rmdir` | `unlink(address) -> c_int`, `mkdir`, `rmdir(address) -> c_int` |
     | `listdir` | `opendir(address) -> Int`, `readdir(address) -> Int`, `closedir(address) -> c_int` |
     | `exists`, `isdir`, `getsize` | `__xstat` |
     | `Pipe` | `pipe(address) -> c_int`, `fcntl(c_int, c_int) -> c_int` with `num_fixed_args=2`, `close` |
     | a copy of a descriptor | `fcntl` as above, `strerror` and those of `print` |
     | the methods of a descriptor that write, `stdout`'s and `stderr`'s too | `write` alone (`wr_*`), once some text is written |
     | other methods of a descriptor | `read` and `close` with `strerror` and those of `print`; `isatty(c_int) -> c_int`, `fchdir(c_int) -> c_int` |
     | `RawFileDescriptor(n)`, which checks `n`, and `isatty(n)` of `std.os` | those of `print`, the second `isatty` too (`ck_*`, `tt_*`) |

     An empty text counts as one (`ws_empty_text`), and so do a t-string, a list
     and a tuple of anything. `out.write()` counts for nothing, nor does a struct
     whose `write_to`, with all that it calls, writes no text to any writer that
     counts and ends no run with a message (`ws_*`, `wt_*`).

     A program that raises, that uses a list or an index, that calls `abort(m)`, or
     that writes to a `String` or makes one of anything but a literal, calls those of
     `print` too, for the message that ends a run. The model does not have that yet
     (`lc_pipe_dup_silent`, `wr_text_write_close`, `wr_generic_writer_text`,
     `ab_*`, #2501). It also has one body for all the types of a
     `Some[Writer]` or `W: Writer`, and does not look into the `write_string` of the
     program's own writer, so a descriptor that is written to only there does not
     count (`wr_generic_writer`, `wr_generic_writer_stdout`, `wr_raw_write_to`,
     `wr_own_writer_raw`, #2501).
   - This is the last error to be found: any error of names, types, flow or
     of a constraint comes first (`ord_*`).
5. **What crosses over.** The C function gets the bits of each argument. When
   the C type is narrower than what is passed, it gets the low bits
   (`wide_arg`), and when `R` is narrower than the C result, the call gives
   its low bits (`narrow_ret`, `narrow_ret8`), of which a `Bool` is the
   lowest (`bool_low`). Arguments that the C function does not have change
   nothing (`more_args`). Words and floats do not count as arguments of each
   other, and what crosses in memory is none of either: `labs(1.5, -5)` and
   `labs((1, 2, 3), -5)` are 5 (`reg_fn_float`, `reg_int_float_mem`). When something is passed or
   taken that is wider than what is there, the upper bits are garbage, and
   a program that reads them is not defined. It may take such a result and
   leave it (`noprint_close`, `val_disc_*`).
6. **`abi("C")`** stands after the parameters, before `->`. The function is
   called as any other: conventions, defaults, keywords, overloads, type
   parameters, methods and results in memory all work (`abi*`). Only its
   type differs.
   - The type is `def(Int) thin abi("C") -> Int`, in either order of `thin`
     and `abi` (`abi_type`, `abi_type_order`). It does not convert to or from
     the type without `abi("C")`: `typeMismatch` (`abi_type_other1`,
     `abi_type_other2`, `abi_conv`, `abi_mixed_list`), nor to a type that
     `raises` (`abi_to_raises`). A method gives what a trait requires only
     when both have the same `abi` (`abi_trait_*`). Two functions that differ
     in nothing else are a `duplicate` (`abi_overload`).
   - It cannot be `raises`. That error, a second `abi`, and an `abi` with no
     argument are found while the header is read, as an error of syntax is
     (`tests/parse/abi.cases.json`). In the body, an uncaught `raise` is
     `raisingCall` (`raise_in_abi`).
   - `abi("Mojo")`, the default, may be written, and may be `raises`
     (`abi_mojo_raises`). The text may be a constant, and `"c"` and `"mojo"`
     work; anything else is `typeMismatch` (`abi_const`, `abi_lower`,
     `abi_case`, `abi_other`, `abi_name`). That error is the first one of its
     signature (`abi_bad_sig`, `abi_bad_first`).
   - What stands there is a `CallingConvention`, which has the members `c`
     and `mojo`: `abi(.c)` and `abi(CallingConvention.c)` equal `abi("C")`
     (`dot_c`, `dot_full`). Another member is `unknownAttribute`
     (`dot_upper`, `dot_unknown`), and `abi(3)` is `typeMismatch` (`dot_int`).
     Any value that is known when the program is compiled works: a constant,
     also a member of the struct, and a conditional (`dot_const2`, `dot_later`,
     `dot_ifelse`, `conv_member`, `conv_bothif`). A parameter in brackets does
     not, nor does the result of a function.
   - `CallingConvention` compares and copies, but does not print
     (`conv_eqtrait`, `conv_lst`, `conv_print`). A literal with one of the four
     texts converts to it, and `CallingConvention("C")` makes one
     (`conv_text_ok`, `conv_call`). Another literal is `typeMismatch`, and no
     other value makes one (`conv_text_bad`, `conv_call_int`, `conv_string`).
   - A function inside another, and a `lambda`, may be `abi("C")` too, and then
     captures nothing (`conv_nested_*`, `conv_n4`, `conv_n9`).
   - `abi` is no keyword elsewhere (`abi_local`, `abi_name_var`).
   - A function passed to C may lack `abi("C")` when its arguments and
     result are words (`bsearch_mojo`).

## Not recorded

- A C function that does not exist. The program fails to link, with no error
  of the compiler's own.
- Errors of `abi` that the compiler reports with no class: a computed `abi`
  that is `"C"` beside `raises`, one that names a parameter in brackets or
  calls a function, and an `abi("C")` function that captures a variable.
- A computed `abi` in the type of a function, `def(Int) thin abi(K) -> Int`,
  or of a function inside another. Both work, and are outside the model's
  subset.
- A program that reads a result, or passes an argument, that is wider than what
  C gives or takes (point 5).
- Code that never runs, where the compiler knows more than the model: a value
  that a call returns or a parameter gets, a field, an element of a tuple,
  `and` and `or`, numbers of other types, and a loop that it runs to its
  end. The compiler accepts a conflict of kinds in such code, and the model
  rejects it. For some of it the answer changes with the level of
  optimization (`good() == 5 and c`), and no such program is recorded.
- `external_call` in a value computed at compile time: the probes are with
  [compile-time code](../comptime/README.md) (`run_c_*`).
- `def main() abi("C")`, on which the compiler never ends
  ([a likely compiler bug](../../../docs/conformance/compiler-bugs/issue-1907-main-abi.json)).
- `def(Int) abi("C") -> Int` without `thin` as the type of a parameter, which
  belongs to closures (#937).

## Tested by prediction

The table of point 4 was found by grouping 37 types of argument and 19 types
of result by pairs, each pair in a program of its own. The random programs of
[c-functions](../c-functions/README.md#tested-by-prediction) use the rest of
the rule.

Random programs then compared the model with the compiler: up to three C
functions each, called with every integer type from functions, loops and
branches that never run (`random/rndffi.py` in the project files). They found
that `Int16` and `UInt16` are two kinds, which the groups had missed.

## Probes

`NAME.cases.json` lists the body of each probe, and `NAME.template` the
declarations they share. The scripts are in the project files under
`c-calls/`.

## Status

Steps 1 to 4 of the loop are done for functions declared `abi("C")` and for
calls that pass and take numbers and small tuples and structs of them. The
model has a definition for each C function that it knows
([MojoGrimoire/Interp/Foreign.lean](../../../lean/MojoGrimoire/Interp/Foreign.lean)),
and a program that calls another one is outside its subset. What it does not agree on is in `behind.json` under #2501.
