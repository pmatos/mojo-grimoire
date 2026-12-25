# Feature: values of a type parameter are copied at their last use

A part of the feature "copy, move or borrow" (#1594) and of generic functions
(#1333)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
What the last use of a variable does elsewhere is in
[transfers](../transfers/README.md), and what `T(copy=x)` does in
[made-copies](../made-copies/README.md).

## Rule

In the body of a function with type parameters, a value whose type is a type
parameter itself, `X`, never moves by its last use:

1. **What takes it by value gets a copy**, and the variable dies right after
   the copy: a `var` parameter (`gc_take`, `gd_two`), a variable
   or a field (`gc_ret`, `gc_assign`, `gd_init_s`), a literal (`gc_li`,
   `gc_two`), an `Optional` (`gd_opt`) and the result (`gc_retp`, `gc_retv`).
   `X(copy=a)` copies too, `X(copy=a^)` included (`ge_1`, `ge_x`).
2. **A copy that nothing reads is made** all the same, and dies at once
   (`gc_unread`). `_ = a` copies nothing (`gd_disc`).
3. **A written transfer moves**: `a^` and `X(move=a^)` (`ge_mv`, `gd_list_arg`).
4. **Only the parameter itself is copied.** A value of a type built from it, such
   as `List[X]`, `(X, Int)` or a struct `Bx[X]`, moves at its last use, and so
   does one of any other type (`gc_tup`, `gc_bx`, `gc_ct`, `ge_conc`). When `X`
   stands for a list, the list is copied (`gd_list_arg2`).
5. **It holds for every kind of type parameter**: of a function, of a method
   (`gc_meth`, `gd_static`), of the struct around a method (`gc_sfield`,
   `gd_static_s`, `gd_init_s`), and one that `Some[…]` stands for (`gc_some`).

## Probes

`functions` holds the places where a value of a type parameter can stand, beside
values of other types, `keywords` the same with `X(copy=a)` and `X(move=a^)`,
`places` methods, structs, loops and other statements, and `others` what the
first three left open.

## Left

The model agrees with 61 of the 84 probes. `behind.json` lists the others, by cause:

- The function also has a value of the very type that `X` stands for, `T`, which moves:
  the model does not tell the two apart (`gc_t`, `gc_taket`, `ge_conc`,
  `gd_eq_t`).
- `X(copy=a)` as a statement of its own copies in a generic function
  (`gd_stmt*`, `ge_un`), and `a = a` copies `a` (`gd_self_asg`).
- A nested function in a generic one (`gd_nest`).
- A call of a generic function with an `out` parameter is rejected (`gd_out*`,
  `g2_outg*`).
- An `Optional` moves once less, and so does `self` into a variable of
  a method that owns it, in functions without type parameters too (`gc_opt`, `gd_opt_conc`,
  `g2_opt*`, `g2_twin*`, `gd_self_type`).
