# Programs of several files: variables without a value and missing returns

The third part of the feature of [modules](../modules/README.md) (#1817),
which continues point 4 of [modules-order](../modules-order/README.md). Two
errors need the paths through a body: a variable that may have no value where
it is used, and a function that can end without its `return`. The compiler
looks for them after every check of names and types.

The variables of a probe have names of their own, `n1`, `n2`, so the message
tells which error came first, and `at` gives its file and line.

## Rule

This rule explains the recorded result of every probe in the folder.

1. **They come after every other error of checking**, whichever file that is
   in (`flow_vs_body`, `rounds_flow_vs_type_unref`), and before those of
   instantiation.
2. **They are looked for in fewer places**: in all functions of the `main`
   file, and in what those can reach, called from a function that never runs
   or not.
   - A function that is only imported, or that only an unreached one calls,
     is not looked at (`flow_chain_named`, `flow_noret_named`,
     `reach_result_type`), nor is another overload (`turns_flow_overl`) or a
     call in a branch that a constant test rules out (`turns_flow_dead_branch`,
     `reach_const_if`, `reach_and_false`). One after a `return` is, and one
     in a `comptime if` that is false (`turns_flow_after_return`,
     `reach_comptime_if`, and `imported_flow_*` in modules-order).
   - A constant reaches what its value calls only where something reached uses
     it. In the `main` file, declaring a constant is such a use
     (`turns_flow_ct_named`, `reach_ct_only`, and `imported_const_flow_*` in
     modules-order).
   - A value or parameter of a struct reaches its destructor and what its
     traits require, copying included, but no other initializer
     (`turns_flow_init_*`, `turns_flow_traitmeth`, `reach_types_ref`,
     `reach_field_type`, `reach_init_other`).
   - A function inside another is a function of its own: only a call or a use as
     a value reaches it (`nested_uncalled`, `nested_two`, `nested_value`). One
     that captures variables is a value where it stands, and so is a `lambda`:
     both are reached with the function around them, called or not
     (`nested_captures`, `nested_lambda_bare`).
   - A function reaches what the default values of its parameters call, also
     where every call gives those parameters (`default_given`, `default_init`,
     `default_trait`); an unreached one and another overload do not
     (`default_uncalled`, `default_overload`).
3. **The files come in the order in which they were found**, not read: the
   `main` file, the modules of its `import` lines, then those of its star
   imports, the last one first, then each `from` import at its turn
   (`rounds_flow_order*`, `v_import_*`, `v_from_*`, `turns_flow_lazy*`,
   and `queue_star_load*` in modules-order). The files of a package stay
   together, sorted by name, its `__init__.mojo` first (`v_pkg_*`,
   `turns_flow_pkg*`). Inside a file the text decides.

## Status

All 123 probes are recorded and explained, and the model agrees on each. The state of
the feature is in [modules](../modules/README.md#status).
