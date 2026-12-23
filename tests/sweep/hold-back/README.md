# Feature: keep, black_box and clobber_memory

A feature of the rule loop (#2055)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
functions of `std.benchmark` that keep the optimizer from dropping a value.
105 public programs use them, nearly always without the rest of
`std.benchmark`.

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The hypothesis, which held, was that a program
cannot see what they do: **each is an ordinary function with an empty body or
one that gives its argument back**.

1. **`keep(x)`** reads any value and returns nothing (`k_values`, `k_elem`,
   `k_generic`, `k_none`). Its parameter is `value` (`k_kw`). A temporary dies
   after the call, and a variable after its last use, which `keep(x)` can be
   (`k_drop`, `k_order`). `keep(x^)` moves nothing (`k_xfer`, `k_xfer2`). A
   type is `typeMismatch` (`k_type`), a function a value like others
   (`k_func`).
2. **`black_box(x)`** gives a reference to `x`, mutable if `x` is: it can be
   assigned to, bound by `ref` and changed by a method (`k_ref`, `k_boxlit2`,
   `k_elem`). A temporary cannot be changed through it (`k_imm`). A variable
   made from it is a copy, so `var ys = black_box(xs)` of a list is
   `implicitCopy` (`k_copyref`).
3. **`black_box(take=v)`** takes `v` and gives it back by a move
   (`k_boxtake`, `k_order`). `v` is copied unless it is given with `^`
   (`k_boxtakeM`).
4. **`clobber_memory()`** does nothing (`k_clobber2`).
5. None of them runs at compile time (`failedEvaluation`, `k_comptime`).
6. They are in `std.benchmark` and `std.benchmark.compiler` (`k_compiler`,
   `k_module`, `k_asmodule`).

## In the model

The three functions are declared by a text in the language itself
([semantics-testing.md](../../../docs/decisions/semantics-testing.md)). What the
model does not do yet is in `behind.json`: it runs `keep` at compile time
(`k_comptime`), and it lacks `import std.benchmark` as a module, nested
functions, and the operator `in` on texts (`k_asmodule`, `k_none`,
`k_boxlit2`).
