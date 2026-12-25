# Feature: values made by `T(copy=x)` and `T(move=x^)`

A part of the feature "copy, move or borrow" (#1594), found with the
constructors of `List` (#1891)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
the two constructors that every type has do to the value they are given. The
names that they and other functions take are in
[keywords](../keywords/README.md), and what `x` and `x^` alone do in
[transfers](../transfers/README.md).

## Rule

1. **Both are calls of a function.** `T(copy=x)` and `T(move=x)` do what a call
   of this function does, for every type `T`:

   ```mojo
   def make[T: Movable](var value: T) -> T:
       return value^
   ```

   The value moves once, by the `return`. `T(move=x^)` takes `x` (`cn_move_kw*`),
   and a value that no variable holds is taken as it is
   (`t1_pr`, `k_rv_*`, `cn_nest`).
2. **`T(copy=x)` moves `x` at its last use.** `x` is an argument by value. So
   the last use of `x` moves it and an earlier one copies it (`cm_decl`,
   `cm_two`, `cm_field*`), in a loop, a branch and a `return` too (`cn_loop*`,
   `cp_branch`, `cn_ret*`). `x` needs a copy, which need not be implicit
   (`rg_nocopy*`). In a generic function, a value of its type parameter is
   copied at its last use too ([type-parameter-copies](../type-parameter-copies/README.md)).
3. **A copy does not move.** When `T(copy=x)` copies, the copy that the copy
   initializer makes is the value, with no move after it (`im_asg_c`,
   `q_live_li`).
4. **An argument takes `x` itself.** Where `T(copy=x)` is the argument of a parameter that
   reads or owns it, or the receiver of such a method, the function of rule 1
   is not called: `f(T(copy=x))` is `f(x)`, but for the kind of copy
   (`cm_rd`, `cm_va`, `cm_two*`, `cn_dm`). So it is for the arguments of a
   constructor and of `append`, and for an `Optional` (`q_h`, `cn_app`, `cn_opt`).
   It is called, and the value moves, for

   - a parameter `ref`, `mut` or `*xs` (`rg_rf`, `q_vs*`, `q_ovs`);
   - an argument or a receiver that the result refers to (`cn_rm`, `cn_same`);
   - an `x` that is a call which returns a reference: what it refers to is
     copied (`q_ref_call*`, `q_rr`).

   `T(move=x)` is called everywhere.
5. **Some places see no move at all**: the argument of `len`, and a value that
   a conditional chooses (`cn_cond`, `k_cond`).
6. **What nothing reads is not made** (`st_*`). A statement `T(copy=x)` is
   `_ = x`. A variable that is given `T(copy=x)` and never read
   takes nothing: `x` is neither copied nor moved, and dies at its last use
   (`rg_un`, `rg_un_live`).
7. **`T(copy=x^)` does not end `x`.** The parameter only reads `x`, so `x` may be
   used afterwards, and `T(copy=x^)` then copies it (`xf_*`, `rg_moved`).
   `x^` must still be the transfer of a variable or a field
   (`xf_borrowed`). `T(move=x^)` ends `x`.

## Probes

`last_uses` and `transfers` hold each place a value can stand in, once with
`T(copy=x)` and once with `x^`. `places`, `calls` and `statements` hold the
places of rules 4 to 6, `functions` and `results` the same places with the function of
rule 1 written in the program, `marked` rule 7, `registers` values that are
passed in registers, and `types`, `whole` and `no_destructor` other types.

## Left

The model agrees with 277 of the 292 probes. `behind.json` lists the others:

- A type that has a copy or a move initializer and no destructor: the last
  use of its variables is not known, so they are copied where the compiler
  moves them, by `T(copy=x)` and by name (`keep_*`, `t1_l*`,
  `cp_struct_trivial_move`).
- A `ref` bound to a part of a call's result, whose argument is not moved
  (`im_ref`), and a copy of a copy that nothing reads (`q_live_unread`).
- `and` of a struct and a `Bool` (`q_and`, #2047).
