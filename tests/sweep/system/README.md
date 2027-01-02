# Feature: the environment, the clock and prefetch

A part of the feature *low-level library functions* (#1906) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). The
first part is [bits](../bits/README.md).

## Rule

This rule explains the recorded result of every probe in this folder. A
probe prints only what is the same on every machine: the names of variables
start with `GRIMOIRE_`, and times are only compared.

1. **The environment** (`std.os`) is a map from names to texts that the
   program starts with and can change.
   - `getenv(name, default)` gives the text, or `default`, which is empty if
     left out, when there is no such name (`en_unset`, `en_default`). A name
     that is set to the empty text is set (`en_setempty`). The result is a
     String of its own, which a later change leaves alone (`en_copy`).
   - `setenv(name, value, overwrite)` sets it and gives `True`. With
     `overwrite` `False` it leaves a name that is set as it is, and still gives
     `True` (`en_set`). `unsetenv(name)` removes it, and gives `True` also when
     there was none. All three count upper and lower case as different
     (`en_case`).
   - A name that is empty or has a `=` in it is never set: `setenv` and
     `unsetenv` give `False` and `getenv` the default (`en_setbad`).
   - `name` and `value` are owned, `var` parameters of type `String`: a
     variable is copied unless it is moved (`en_var`, `en_move`). A number is
     `typeMismatch`, and so is a view of a String (`en_int`, `en_span`).
     Defaults and keywords are the settled ones (`en_deforder`, `en_none`,
     `en_kwbad`).
2. **The clock** (`std.time`). `perf_counter_ns()` and `monotonic()` give an
   `Int`, `global_perf_counter_ns()` a `UInt64`, all in nanoseconds, and
   `perf_counter()` a `Float64` in seconds. They read one clock, which is
   above 0 and never goes back (`ti_type`, `ti_order`, `ti_twice`). Its value
   means nothing by itself.
   - A program that waits for a time to pass goes on (`ti_busy`).
   - `sleep(s)`, with `s` an `Int` or a `Float64` in seconds, returns after at
     least that long, and at once for 0 or less (`ti_sleep`). Another number
     type is `noMatchingInit` (`ti_sleepu`, `ti_sleepstr`).
   - `time_function(f)` calls `f` once and gives the time in nanoseconds
     (`ti_tf`), or raises what `f` raises (`ti_tfraise`). The time is an `Int`
     (`tf_type`, `tf_type2`). It takes a function without parameters and
     without a result, also a closure or a `lambda` (`tf_b`, `tf_lam`); anything
     else, and a variable that holds a function, is `noMatchingInit`
     (`tf_args`, `tf_res`, `tf_int`, `tf_val`).
3. **`prefetch(p)`** (`std.sys`, also `std.sys.intrinsics`) takes a pointer to
   a number and does nothing that a program can see (`pf_plain`). The address
   may be anywhere: past the end of a list, in no memory, or not aligned
   (`pf_addr`, `pf_list`, `pf_misal`).
   - It is a use of the pointer, so its target lives until then (`pf_death`,
     `pf_dead`), and an invalid pointer is `invalidatedReference`
     (`pf_invalid`). The place of `Pointer(to=xs[i])` is still checked
     (`pf_oobv`, `pf_oob`).
   - A pointer to anything but a number, `Bool` included, and a value that is
     no pointer are `typeMismatch` (`pf_struct`, `pf_string`, `pf_bool`,
     `pf_int`, `pf_list_2`).
   - The options are a parameter, `PrefetchOptions().for_write()` and the like
     (`pf_opts`), known at compile time (`pfo_const`, `pfo_var`), which may
     have the keyword `params`. With `for_write()` a read-only pointer is
     `violatedConstraint`, once the function is instantiated (`pf_writeimm`,
     `pfo_writeimm_g`, `pfo_writeimm_unused`). Another type is `typeMismatch`,
     two values `arityMismatch` and another keyword `unexpectedKeyword`
     (`pfo_int`, `pfo_two`, `pfo_kwbad`).
   - `PrefetchOptions()` is a value that copies, with no `==` and no `print`
     (`pfo_print2`, `pfo_eq`, `pfo_print`). Its fields and their types are in
     [vector-memory](../vector-memory/README.md).

## In the model

The environment and the clock depend on the machine, and the model gives
them a fixed meaning: the environment starts empty unless the run names
variables, and the clock moves on by a fixed step at each reading and by the
length of each `sleep`. Both are choices of the model and not part of the
rule, which allows any others.

`prefetch` is a function that takes a pointer to a number and has an empty
body. The model keeps its options only to check the pointer.

## Not recorded

- A closure that captures variables, given to `time_function`: the model finds
  two forms that fit alike, a gap of closures (#937).
- `getenv` or a clock at compile time, "function instantiation failed", with
  no class.
- A name or a value with a zero byte in it is cut there.
- A pointer made from address 0, which ends the program at the pointer
  ([allocations](../allocations/README.md)), and `from os import getenv`,
  which has no class yet ([modules](../modules/README.md)).
