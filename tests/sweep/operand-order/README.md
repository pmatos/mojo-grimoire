# Feature: operand order

The first feature taken through the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers the order in which one operation, such as a call, a method call,
an operator, `print`, a construction or an assignment, evaluates, moves,
copies and reads its operands. Destruction then follows the rule of
another feature: a value dies right after the last step that uses it.

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis came from the results quoted in the folded issues below;
the probes of step 3 of the loop added the late getters of `Int`, the
stores through a setter and the literals that stand on their own.

A *late getter* is a subscript of a struct that declares both
`__getitem__` and `__setitem__`, such as `r[k]`. `Int` is
`SIMD[DType.int, 1]`, which declares both
([semantics-int-index.md](../../../docs/decisions/semantics-int-index.md)),
so an index into an `Int`, `n[i]`, is a late getter too: each `f_two_`
and `f_one_` probe gives the result of the `b_` probe of a struct's late
getter that it copies, less the getter's own line, and the other `f_`
probes follow the same steps. Any other subscript, such as an element of
a list, is a place.

One operation takes its operands in five steps:

1. **Evaluate.** In the order of the text, depth first:
   - every nested call that is not a late getter runs, also inside a
     literal operand (`l_print_getter_call`), and gives a value or a
     reference;
   - every index of a place is evaluated to its value, with the calls and
     late getters inside it, so the place is located then (`m_`, `i1574`).
     It is evaluated once, also in an augmented assignment (`c_add_*`), and
     a temporary in it ends then, before the value runs (`tx_*`).
2. **Load.** In operand order, from the right for a reflected operator:
   - an operand that a `var` parameter or a struct field takes by copy is
     copied,
   - a literal is built from its elements, which it loads one by one by
     this same rule, and what an element refers to lives until then (`tl_*`),
   - a late getter loads and reads its index, then calls its getter.

   Late getters that a parameter takes `ref` come before all of these, in operand
   order, since each needs a temporary for its value (`r_ref_getter*`, `t_ref_*`).
3. **Read.** In the same order, plain places, such as variables and
   fields, are read, and the references: the places located in step 1,
   such as an element of a list, and the references that calls and
   getters returned. In a literal, only the references wait for this step,
   until the other elements are loaded.
4. **Move.** The transfers, as `x^`, take their values. So `f(t1^, t1)`
   copies `t1` before it moves it (`b_one_VM_VC`), and so does the literal
   `[t1^, t1]`, with a type or without (`r_lit_untyped_move_then_read`, `t_lit_*`).
5. **Run.** The operation runs. Operands that it takes by reference are in
   use until it is done.

A late getter passed `mut` is copied into a temporary, which the call
changes. It takes its turn in step 3, in operand order with the plain
places: it loads and reads its index, then calls its getter
(`f_mut_*`, `g_mut_*`). So a later operand's late getter runs before
it, and a plain place read after it sees what its index changed. Once
the operation is done, the setter stores the temporary back, and it
loads and reads the index again. What only the call used dies first;
what the index reads again lives until the store, even when another
operand reads it last (`o_wb_*`). Passed `ref`, an index into an `Int`
is an operand like any other (`f_ref_*`).

What a late getter takes by a transfer, as in `a[c^]`, moves when the getter is called. So an operand
that the operation has read by then may still use `c`, as the literal in `f([c.n, 1], a[c^])` does
(`i1541`, `t_move_*`), while one that it reads later finds it moved: `f(c.n, a[c^])` is `uninitializedUse`.

A tuple literal copies its elements in step 2, in order, so `var t = (i, k[i])` keeps the `i` from before the
getter changes it. One that is the whole value of a `return`, of an assignment or of a `var` with a type
reads its elements as a call does (`t_tuple_*`).

The operator `in` takes its right operand first in every step, as the method `__contains__` of that operand
does with the left one as its argument (`t_in_*`). `String(a, b)` reads its arguments as `print` does
(`f_str_two_*`).

A getter that takes a place `mut` changes it, whatever its body does
(`r_nochange`). That change invalidates every reference into an element
of a list that the place holds, located in step 1 and still in use when
the getter runs. A late getter runs in step 2, or in step 3 when it is
passed `mut`, in operand order: from the right for a reflected operator
(`r_radd_var`). The use of a reference ends:

- when it is copied in step 2, for a `var` parameter, a field taken by
  copy or an element of a literal operand, which the literal copies
  when it is built (`r_var_*`, `r_lit_*`, `i1463_2`);
- when it is read in step 3, for a value passed `read` by value, such as
  an `Int` or a `TrivialRegisterPassable` struct (`r_mut_before`,
  `r_trivial_before`);
- once the operation is done, for any other operand passed `read`, such
  as a `String` or a struct, and for one passed `mut` or `ref`
  (`r_str_mut_before`, `r_struct_before`, `r_ref_param`).

So `two(m[xs], xs[0])` is `invalidatedReference` when the getter of `m`
takes `xs` `mut`: the getter runs in step 2, before `xs[0]` is read in
step 3 (`i1463_*`). This holds in every operation, `op=` through a
setter included (`r_store_add`), but not for `s[I] = V`, whose setter
runs once the value is read (`r_store_grow`). A nested call runs in
step 1, in the order of the text, so it does not invalidate a reference
located after it (`r_nested_call`, `r_place_index`).

The index of a late getter that takes it `ref` is built in its turn,
when the operation reaches it: a literal or a call there runs as an
operation of its own, so its getters change their places then
(`r_ref_lit_*`), a reference bound before the operation and read after
it is invalidated (`r_ref_lit_bound*`), and the elements of the literal
are copied then (`r_mi_lit_*`). A place, or a call that returns a
reference, passed `ref` stays a reference until the getter runs
(`r_ref_index_elem*`, `r_mi_refcall*`). A late getter that returns a
reference is called in its turn there, but what it returns stays a
reference until the getter that takes it runs (`r_ref_getter_index_*`). A literal passed `read` or `var`
is built when its getter runs, so a getter before it invalidates the
references in it (`g_l_*_lit_*`, `g_l_*_xim_*`). A store `s[I] = V` takes
its index as the getter of `s` takes it, whatever its setter takes
(`r_set_conv_*`, `r_set_ref_lit*`).

An index that an `@implicit` initializer converts is converted by the call of
the getter, when the getter takes it by value. So in `d[1] + five()`, `five` runs
first, then `1` is converted, the getter runs and the converted value dies, and
the setter that stores the element back converts `1` once more (`conv_*`). The
index itself is read then too: `d[i] + inc(i)` converts the changed `i`
(`conv_var_*`), while a call in it runs in step 1 (`conv_call_*`). A getter that
takes its index `ref` needs a place, so there the index is converted in its
turn, once, also for `op=` and for a store, and dies after the setter
(`conv_rv_*`, `conv_rr_*`). A value that the program itself makes, `d[U(1)]`, is
made once, in step 1 (`conv_made_*`).

When a late getter passed `mut` is stored back, each index that its
setter takes `mut` must be a place that may change, or a reference into
one. A read-only place is `immutablePlace`, and so is a value built in
its turn (`r_set_conv_ref_mut*`, `r_set_conv_*readonly*`). An index that
the getter takes by value and that is itself a late subscript is stored
back through its own setter, so only its receiver must be able to change
(`r_set_conv_mut_getter_index*`). So it is after every call that changes an
index, a getter's too, at any depth: `print(m[g[k]])`, where the getter of `m` changes its index,
stores the change through the setter of `g` (`back_*`). A getter that returns a reference into
its index, not into `self`, changes what the index names, and no setter runs, unless the index
may not change (`back_into_*`, `ri_*`). Where the origin names several places, all of them must be able to
change, or the setter runs (`ri_both*`, `ri_two*`). An index that is a variable, an element
of a list or what a getter returning a reference gives is changed through
that place when the setter changes it (`r_set_conv_mut_index_*`), and a
literal of one `Int` is a value built for the setter, so it is
`immutablePlace` too (`r_set_conv_lit_var_index`).

An index into an `Int` that is not itself an operand of the operation
follows the rule of what holds it. In the index of a place it is
evaluated in step 1 (`f_listidx_*`). Under a unary operator or `and`,
it belongs to a nested call, which runs in step 1 (`f_neg_*`,
`f_and_*`). A field or an element of a list as its base is located as
a variable is (`f_field_*`, `f_elem_*`).

A literal of one `Int` on the left of an operator is loaded after the
operand on its right, as if the operator were reflected: in
`[r[k]] + z[k]`, the getter of `z` runs first (`f_op_LG_*`,
`f_op_LNG_G`).

A literal that is the whole value of a `var` with a type or of an
assignment is not an operand: its elements are taken one by one, each by steps 1 and 2 in its
turn (`l_var_*`, `l_set_*`, `f_literal_*`). The references in it are
still read once every element is loaded (`l_var_place_grow`), and a
nested literal is built in its turn (`l_var_nested_place_grow`, `i308_6`). A
`var` with no type takes its literal as an operand: its elements are
loaded in order, so a late getter invalidates the elements after it
(`r_lit_untyped`, `r_lit_untyped_rev`), and a reference that a getter
returns in it is read when the literal is built
(`r_lit_untyped_ref_getter*`).
A literal is a new value, not a place: it does not alias the places it
reads (`i1464_1`), and it cannot be passed `mut` (`i1464_2`). A literal
of one `Int` that holds an element of a list, passed to a call, is built
with the call's other literals, when the call loads its operands: it
copies the element then, so a late getter that changes the list in a
later step does not invalidate it (`r_lit_elem_*`).

An assignment takes the value and the indices of its target as its
operands:

- To a place, such as a variable, a field or an element of a list, the
  target's indices are evaluated in step 1, as every index of a place is,
  before the value (`c_set_*`, `c_add_*`).
- To a late getter, `s[I] = V`, the setter stores the value. It takes its
  operands from the right, as a reflected operator does: in steps 2 and
  3 the value comes before the index, while the calls inside the index
  still run first, in step 1 (`g_set_*`, `h_set_*`, `i1566_1`).
- `n[I][J] = V` with `n` an `Int` reads `n[I]` into a temporary, stores the
  value there, and stores the temporary back into `n`. So a getter in `I`
  runs twice, and one in `J` once. What the value and `J` use last dies
  between the two runs, and what `I` uses last dies at the second one, as
  the getter's own arguments do (`n_nest_*`, `t_again_*`).
- `s[I] op= V` to a late getter reads the element with the getter and
  stores the result with the setter. In steps 2 and 3 the value comes
  first, then the index for the getter; the setter loads and reads the
  index again. So the calls inside the index run once, whatever their
  type (`j_strkey_C`), but its late getters run twice (`g_add_*`,
  `h_add_*`, `i1577`). The operator is the element's in-place one, such
  as `Int`'s `__iadd__`, so the value must convert to its argument: a
  value with only `__radd__` is `typeMismatch` (`j_radd_*`). A `String`
  key that the getter takes `var` is used up there, so the setter's use
  of it is `uninitializedUse`, whether it is moved with `^` or the
  temporary of a call (`j_varkey_move`, `j_varkey_call`). For the temporary
  that is
  [a likely compiler bug](../../../docs/conformance/compiler-bugs/issue-1582-used-up-index.json).
  An `Int` key is copied, so the setter gets it too (`g_i_var_*_opeq`). A key
  the getter borrows is used by both (`j_key_call`).
- When the getter returns a mutable reference, as a getter on `ref self`
  or `mut self` does, `s[I] op= V` does not call the setter: the in-place
  operator changes the element through the reference (`j_refget_add`,
  `j_refget_set`, `j_refget_val`). It takes its operands from the right:
  in step 2 the value's late getters run, then those of the index, each
  once, then the getter of `s`, and in step 3 the plain places of the
  value are read (`j_refget_self`, `j_refget_idx`, `j_refget_valget`,
  `j_refget_del`). Passed `mut`, such a getter takes its turn in step 3,
  as a late getter passed `mut` does (`j_refget_mutarg`). A struct element must declare the operator
  (`j_refget_struct`, `j_refget_iadd`). A getter on `self` returns an
  immutable reference, so the setter stores the result (`j_refget_imm`).
  `s[I] = V` always uses the setter (`j_refget_assign`). A getter with no
  setter is not late: its subscript is a place, located in step 1
  (`j_refnoset`).

A value dies at the last step that uses it. What several loads use dies at
the last of them. The sources of earlier copies die before the next
literal or getter takes its own operands. The order in which several
values die at one point belongs to the destruction feature, #1592:
`i1576`, where a `var` parameter that the value was made from dies after
the holder of the assigned element, moved to `../destruction/`.

## Probes

[PROBES.md](PROBES.md) says what the probes of each prefix test.

## Status

Every probe is recorded, and the rule above explains each result.
[STATUS.md](STATUS.md) lists the probes on which the model is behind, and
what step 4 of the loop still has to model.
