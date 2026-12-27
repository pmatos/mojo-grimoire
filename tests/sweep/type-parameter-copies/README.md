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
   `X(copy=a)` copies too, `X(copy=a^)` included (`ge_1`, `ge_x`), and even
   as a statement of its own, where the copy dies at once and the same line for a
   known type makes nothing (`gd_stmt*`, `ge_un`, `gc_gen*`, `al_*`). A name that
   stands for `X` is `X` (`al_2`), and one that stands for a known type is
   that type (`al_1`).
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
`places` methods, structs, loops and other statements, `statements` copies that
stand alone, and `others` what the first three left open.

## Left

The model agrees with every probe. When a value
that moves at its last use runs no move initializer is in
[silent-moves](../silent-moves/README.md) (`gc_opt`, `g2_twin*`, `gd_self_type`).
