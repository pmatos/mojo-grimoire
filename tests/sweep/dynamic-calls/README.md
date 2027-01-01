# Feature: calls of the functions of a loaded C library

The other half of the feature of #2506
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): how a
program calls a C function by its name in a library that it opened, with
`h.call` and with `h.get_function`. How `h`, an `OwnedDLHandle`, opens a library and how long
it lasts is in [dynamic-libraries](../dynamic-libraries/README.md). It combines
with settled rules: calls of C functions ([c-calls](../c-calls/README.md)), what
those functions do ([c-library](../c-library/README.md)), and calls with any
number of `read` arguments.

In one sentence: such a call is one of `external_call`, but its name is looked up
when it runs, and nothing compares it with another call.

## Rule

1. **`h.call[NAME, R](arguments)`** does what
   `external_call[NAME, R](arguments)` does ([c-calls](../c-calls/README.md),
   points 2, 3 and 5): the name must be known when the program is compiled, `R`
   must be `RegisterPassable`, the arguments are borrowed, a pointer argument is an
   access of what it points to, and the bits that C does not define are not
   defined here (`ca_*`, `cb_family_*`). It differs in this:
   - The brackets have names, `name` and `ReturnType`, in any order, and `R` may be left out:
     it is then `NoneType` (`ca_name_kw`, `ca_ret_kw`, `ca_ret_default*`). Next may
     come the types of the arguments, to which those convert, one for each, or
     `arityMismatch` (`ca_types*`). There is no `num_fixed_args`
     (`mo_fixed_args`), so a `Float64` for `snprintf` is not defined.
   - `R` may be `Never`, for a function such as `exit` that does not come back
     (`cl_never`, `cl_function_never`), and here it may be a type `def(…) thin
     abi("C") -> …`, for a C function that gives a function (`cl_cabi_result`, `cl_dlsym`).
   - **A `String` is an argument like any other.** It crosses in memory, as every
     value of more than 16 bytes does, and takes no register: `labs(s, -5)` is 5
     (`cb_string_first`, `ca_arg_string_extra`). A text literal and a struct with no fields
     pass nothing at all, and a `StaticString` passes its address and its
     length (`cb_empty_*`, `mo_static_first`).
   - **No two calls have to agree** on the kinds of what they pass, neither with
     each other nor with an `external_call` of the same function
     (`ca_two_kinds*`, `gf_fn_kinds`, `ex_floor_other`).
   - **The name is looked up when the call runs**, after the arguments
     (`ca_missing_order`). When it is not there the program ends at once, in a
     `try` too, with no `finally`, no destructor and no text that `puts` still
     holds, and raises nothing (`cl_missing_*`). NAME ends at its first zero byte. It writes
     `ABORT: Mojo/stdlib/std/ffi/__init__.mojo:798:18: symbol not found: NAME`
     (`ca_missing*`, `ca_atexit`). A call that does not run does no harm
     (`ca_missing_dead`, `ck_guard_call`).
   - `h` is an argument that is borrowed. So it may stand among the others too, as `h^` as well (`lf_moved_in_*`), and a pointer
     that can change `h` may not: `argumentExclusivity` (`ca_arg_handle`,
     `bw_pointer_arg`).
2. **`h.get_function[R](name)`** gives the function as a value, `f`, and raises
   `symbol not found: NAME`, with the whole `name`, when it is not there, before the arguments of a
   call that follows run (`gf_missing*`, `gf_name_order*`). `name` is a `String` as
   `check_symbol` takes it, so it may be computed while the program runs (`gf_name_computed`).
   - `R` is as in point 1. A type `def(…) abi("C") -> …` for it, the form of
     older versions, is `violatedConstraint` in code that can run, which leaves out a function that
     nothing calls, `if False` and what follows a `return` (`tw_cabi_*`). One
     without `abi("C")` is allowed (`gf_ret_cabi`, `gf_ret_thin`, `cl_raising_result`,
     `mo_cabi_*`), and one without `thin` is `typeMismatch` (`cl_closure_result`).
     - That error is found after those of names, raising and flow, and before
       one of kinds (`tw_cabi_*`). A failed `comptime assert` in the same function is found first,
       wherever it stands (`tw_cabi_and_assert`, `tw_assert_and_cabi`).
   - `f(arguments)` is a call as in point 1. The types of the arguments may
     stand in brackets, `f[Int](-3)` (`gf_fn_*`).
   - `f` copies without a call and fits in registers. It has no other use: it does not
     print, compare or convert to a function type, and has no `Bool` (`gf_fn_print`,
     `gf_fn_eq`, `gf_fn_as_*`, `gf_fn_bool`).
   - In a list, a dictionary or a tuple it is a value like any other, also in `enumerate`, `zip`, `reversed`,
     a comprehension and `swap`, whether a variable, a field or a parameter gives the list (`en_param_*`), and as the `value` of an entry of `d.items()`, `e.value(x)`. A
     method's result may have its type, `type_of(self.h.get_function[R](name))`, wherever the method stands (`en_*`).

## Not recorded

- A type `abi("C")` for `get_function` where only a variable's value rules the code
  out: `-O0` rejects it and `-O3` does not.
- What C does not define: a text literal or a `None` where C reads a register,
  a `String` given to a function that takes a text, and a floating-point argument
  of `printf` and the like. Two such programs gave another number at `-O0`.

## Probes

`NAME.cases.json` lists the body of each probe, and the templates of
[dynamic-libraries](../dynamic-libraries/README.md) what they share. `ca_` and
`cb_` use `call`, of which `cb_family_*` has a sample of each kind of C function
that the model has. `gf_` uses `get_function`, and `mo_` is about both. `cl_` is about both too, with some longer programs in `cl_real_*`.
`en_` has functions in loops, containers and signatures.
`lf_` is about how long a library and its functions last, `ex_` and `kd_` are about the
kinds of the handle's own C calls, and `tw_` has programs with two errors. The rules of
those three are in the other folder, where the `ck_` and `bw_` probes are.

## Tested by programs

159 programs from 53 templates put a handle, or a function of one, into settled features:
loops, handlers, structs, traits, closures, containers, `swap`, generic functions, `match` and
conditionals. All but one kind agreed: a conditional of two functions of one handle, as in `lf_ternary_values`.
Any struct with an origin parameter was refused there, and in `type_of` and a comprehension. The
model takes them now (`ternary/held_*`).

A review then wrote some 300 more programs. They led to the rules on loops and `swap`
([held-pointers](../held-pointers/README.md), `lp_*`), values that nothing uses (`rz_*` there), the order of signatures
([type-of](../type-of/README.md), point 11), calls on an entry ([generic-methods](../generic-methods/README.md), point 6)
and names of the program's own (`on_*` in the other folder).

## Status

The model has the feature: the handle and its functions are a text in Mojo
(`MojoGrimoire.Parse.dynamicSource`), and `MojoGrimoire.Interp.callLibrary` calls what an address leads
to ([decisions](../../../docs/decisions/semantics-c-functions.md)). `behind.json` has:

- a place that only the type of the result names (`mo_ret_text`, #2501), as in
  [type-arguments](../type-arguments/README.md), point 3;
- the class of an error (#2501): `[f]` and `(f, 1)` after a move of the handle (`lf_moved_list`,
  `lf_moved_tuple`), as for any pointer, `*[c_int]` in the brackets of a call (`cb_kw_types`), and a lambda that
  uses a list around it, given to `map` (`en_map`), as for a list of numbers;
- `cbrt`, a C function that the model does not run (`cb_cbrt`, #2501);
- a loop over `enumerate` of a list of functions that a parameter gives, and of a `zip` of two lists of them
  (`en_param_enumerate`, `en_param_enumerate_open`, `en_enumerate_zip`, #2501), as for any struct with an origin
  parameter ([held-pointers](../held-pointers/README.md#status)). The loops over the list itself, `zip` and `reversed` agree.
