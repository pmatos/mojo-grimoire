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
     It is evaluated once, also in an augmented assignment (`c_add_*`).
2. **Load.** In operand order, from the right for a reflected operator:
   - an operand that a `var` parameter or a struct field takes by copy is
     copied,
   - a literal is built from its elements, which it loads one by one by
     this same rule,
   - a late getter loads and reads its index, then calls its getter.
3. **Read.** In the same order, plain places, such as variables and
   fields, are read, and the references: the places located in step 1,
   such as an element of a list, and the references that calls and
   getters returned. In a literal, only the references wait for this step,
   until the other elements are loaded.
4. **Move.** The transfers, as `x^`, take their values. So `f(t1^, t1)`
   copies `t1` before it moves it (`b_one_VM_VC`).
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

A literal that is the whole value of a `var` or of an assignment is not an
operand: its elements are taken one by one, each by steps 1 and 2 in its
turn (`l_var_*`, `l_set_*`, `f_literal_*`). The references in it are
still read once every element is loaded (`l_var_place_grow`), and a
nested literal is built in its turn (`l_var_nested_place_grow`, `i308_6`).
A literal is a new value, not a place: it does not alias the places it
reads (`i1464_1`), and it cannot be passed `mut` (`i1464_2`).

An assignment takes the value and the indices of its target as its
operands:

- To a place, such as a variable, a field or an element of a list, the
  target's indices are evaluated in step 1, as every index of a place is,
  before the value (`c_set_*`, `c_add_*`).
- To a late getter, `s[I] = V`, the setter stores the value. It takes its
  operands from the right, as a reflected operator does: in steps 2 and
  3 the value comes before the index, while the calls inside the index
  still run first, in step 1 (`g_set_*`, `h_set_*`, `i1566_1`).
- `s[I] op= V` to a late getter reads the element with the getter and
  stores the result with the setter. In steps 2 and 3 the value comes
  first, then the index for the getter; the setter loads and reads the
  index again. So the calls inside the index run once, whatever their
  type (`j_strkey_C`), but its late getters run twice (`g_add_*`,
  `h_add_*`, `i1577`). The operator is the element's in-place one, such
  as `Int`'s `__iadd__`, so the value must convert to its argument: a
  value with only `__radd__` is `typeMismatch` (`j_radd_*`). A key that
  the getter takes `var` is used up there, so the setter's use of it is
  `uninitializedUse`, whether it is moved with `^` or the temporary of a
  call (`j_varkey_move`, `j_varkey_call`). A key the getter borrows is
  used by both (`j_key_call`).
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

Each program prints what it does, so the order of its lines shows the
order of the steps.

- `a_CTX_X_Y`: two operands, one that changes a counter `k` and one that
  reads it. `CTX` is a free call (`call`), `print`, a `@fieldwise_init`
  construction (`init`) or `+` (`op`). Kinds: `P` reads `k`, `L1` is
  `[k]`, `L2` is `[k, 0]`, `RR` is a call that returns a reference to
  `k`, `C` is a call that changes `k` (`bump(k)`), `G` is a late getter
  that changes `k` (`r[k]`).
- `b_two_X_Y`: two operands over two values, `t1` and `t2`, whose
  destructors print. Kinds: `VC` copies into a `var` parameter, `VM`
  moves into one, `RD` borrows, `FD` reads a field, `LN` is a literal
  of a field, `GT` is a late getter indexed by a field, `CT` is a call
  that reads the value. The order of `del` lines shows when each value's
  last use happened.
- `b_one_X_Y`: the same, with one value in both operands.
- `c_set_I_V` and `c_add_I_V`: `xs[I] = V` and `xs[I] += V`, with an
  index and a value that read or change `k`.
- `d_*`: programs that the reviews of #1538 and #1540 found, on which `main`
  and the compiler differed.
- `e_ref_getters_CTX`: two subscripts of one struct whose getter changes it
  and returns a reference into it, as the operands of a call (`call`), a
  method call (`method`), `print`, a `@fieldwise_init` construction
  (`init`), a literal (`literal`) and a chain of operators (`chain`). The
  rule says that both getters run before either reference is read, as
  #1550 showed for an operator.
- `f_CTX_X_Y`: an index into an `Int`, `n[peek(k)]` (`NC`) or `n[z[k]]`
  (`NG`), beside a call that changes `k` (`C`) or a late getter (`G`), in
  a call, `print`, a construction, `+`, a method call and a literal that
  is the value of a `var`. `peek` and the getter of `z` print and give 0.
  `NR` and `GR` are `n[xs[0]]` and a call that appends to `xs`. `f_two_*`
  and `f_one_*` are the `b_` probes of a late getter, `w[t1.n]`, with an
  index into an `Int`, `n[t1.z]` (`NT`), where the field `z` holds 0.
  `f_mut_*` and `f_ref_*` pass `n[z[k]]` to a `mut` or a `ref`
  parameter, beside a call, a late getter or `k` (`P`). `f_listidx_*`
  index a list with it, `f_neg_*` and `f_and_*` put it under `-` and
  `and`, `f_field_*` and `f_elem_*` index a field and an element of a
  list, and `f_str_*` pass it to `String`, `f_str_two_*` with two
  arguments. `f_call_NZR_GR` is `n[z[xs[0]]]` beside a call that appends
  to `xs`, and `f_mut_NR_GR` passes `n[xs[0]]` `mut` beside it.
  `f_call_NNG_C` and `f_call_NND_C` nest an index into an `Int` in the
  index of another, `n[n[z[k]]]` and `n[m[d.v]]`, where `d` dies once it
  is read. `f_op_LG_G`, `f_op_LG_NG` and `f_op_LNG_G` put a literal of
  one `Int` on the left of `+`. `f_set_SG_NG` is `s[r[k]] = n[z[k]]`.
- `g_mut_X_Y`: `s[z[k]]` (`SG`), a subscript of the struct of the `g_`
  probes, passed `mut` beside a call or a late getter.
- `g_set_I_V` and `g_add_I_V`: the `c_` probes with a struct whose getter
  returns a value, and whose setter prints, as the target. `g_add_str_G`
  and `g_add_V_C` are `s[r[k]] += V` where the element is a `String` or a
  struct with `__iadd__`.
- `h_set_I_V` and `h_add_I_V`: `n[I] = V` and `n[I] += V` into an `Int`.
  The index is a call that changes `k` (`ZC`), a late getter that changes
  `k` (`ZG`), both giving 0, or `xs[0]` (`XS`). The value is a call (`C`),
  a late getter (`G`), `k` (`P`) or a call that appends to `xs` (`GR`).
  `h_set_NZG_C` and `h_add_NZG_C` store into `n[z[k]][0]`.

- `j_*`: probes from the review of the second step-4 PR (#1582).
  `j_radd_N` and `j_radd_S` are `n[k] += v` and `s[k] += v` with a
  value that has only `__radd__`, and `j_strkey_C` a setter with a
  `String` index that runs a call. `j_varkey_*` and `j_key_call` pass a
  `String` key to a getter that takes it `var` or borrows it, and
  `j_vk_*` take such a key in an assignment, a nested index and a
  variable. `j_transfer_twice` is `take(d^, eat(d^))`, which moves `d`
  twice. `j_refget_*` use a getter that returns
  a reference, beside a setter. `j_refval_N` is `n[z[q.a]] = q[0]`, and
  `j_del_N` is `n[t[d.v]] += p(1)`, where `d` dies once its field is
  read.
- `k_*`: probes from the third step-4 PR (#1582). `k_nested_struct*`
  store through `s[J][0]`, where `s` has a getter and a setter and its
  element is an `Int`, with `J` an element of a list, a place a getter
  returns, or a variable. `k_refnoset_assign` assigns through a getter
  that returns a reference and has no setter. `k_mut_self_add` uses a
  `mut self` operator on a setter's element, and `k_mut_imm_base` passes
  `mut` a subscript of an immutable base.
- `n_*`: probes from the review of that PR. `n_key_*` and `n_idx_owner`
  pass `mut` a late getter whose key is a call, a literal or what a
  value owns. `n_temp_*`, `n_drop_*`, `n_getraise` and `n_err_*` raise
  in the getter, the call or the setter, and destroy the temporaries.
  `n_inval_*` hold a reference that the stored-back element invalidates.
  `n_nest_*` pass `mut` or store into a late getter inside another, and
  `n_refnoset_mut` passes `mut` a getter that returns a reference and
  has no setter.
- `o_*`, `p_*`, `q_*`: probes from the later reviews of that PR. `o_wb_*`
  store back after a call whose other arguments read the index last,
  and after a method, a constructor or a function value. `o_raise_*`
  raise there, `o_err_*` misfit beside a setter subscript, and
  `o_refnoset_*`, `o_overload_mut` and `o_method_*` use the subscript as
  a field's base, an overloaded call's argument or a receiver. `p_*` pass
  a `var` copy beside a subscript stored back. `q_*` extend `o_*`.
- `l_CTX_*`: a literal that holds a late getter and a call, or an element
  of a list and a call that appends to it, as an operand (`print`, `call`,
  `op`) or on its own, as the value of a `var` (`var`) or of an assignment
  (`set`).
- `m_CTX_X_Y`: an element of a list, `xs[k]` (`XP`), `xs[r[k]]` (`XG`) or
  `xs[idr(k)]` (`XRR`), beside a call (`C`) or a late getter (`G`).

Every index into an `Int` in these probes is 0 on the compiler too: the
compiler ignores the index, which is a compiler bug, and the model checks
it as an array's of length 1 (D-0009), so another index would test that
ruling, not the order.

## Status

Every probe is recorded, and the rule above explains each result. The
model agrees on 434 of the 466 probes. It is behind on 32, which step 4
of the loop is to model:

- `f_str_two_NG_C`: an index into an `Int` as an argument of `String`
  with two arguments. The model reads it in step 1, before the call
  beside it changes `k`.
- `i1463_1` to `i1463_5`: a late getter that changes a list does not
  invalidate the model's references into it in a call, a method call,
  `print` and an operator. The model agrees on `range` (`i1463_6`) and on
  the other order (`i1463_7`).
- `i1464_1` and `i1464_2`: the model does not keep a one-element literal
  apart from the place it reads. It reports `argumentExclusivity` for the
  first, and passes `k` `mut` in the second.
- `i1452`: a literal `[k]` of one `Int` is built in its turn, before a
  later getter changes `k`. The model reads it as it reads `k`, after
  the getters.
- `i1539`: a literal that a returned reference points into is built when
  its call loads its operands, after a nested call has changed `k`. The
  model builds it first.
- `i1541`: a literal that reads `c`, then a move of `c` in the index of
  a later getter. The model rejects the program as a use of an
  uninitialized value.
- `i1574`: what a returned reference in the index of an assigned element
  points into dies before the value is evaluated. The model destroys it
  after the value.
- `j_radd_N` and `j_radd_S`: the model types the value as for `x += v`
  into an `Int`, but rejects a value that cannot be copied as
  `implicitCopy` before the misfit, as it does there (Appendix A, #186).
- `k_nested_struct`, `k_nested_struct_place` and `k_nested_struct_set`:
  a store into `s[J][0]`, where `s[J]` is a struct's element read late.
  The compiler reads `J` after the value, and stores the element back
  through the setter. The model rejects these as `notAList`.
- `n_nest_del`: `n[t[d.v]][0] = 3`, where `d` dies once its field is
  read, before the getter runs again to store the element back. The
  model keeps `d` until after the store. With one `Int` level, as in
  `j_del_N`, it agrees.
- `o_refnoset_intelem` and `q_refnoset_*`: `inc(g[p(0)][0], p(3))`,
  where the getter of `g` returns a reference and `g`'s struct has no
  setter. The model takes such a subscript as a place only as a whole
  argument, as the receiver of a struct's method, and under a field or
  an element of the target of `=`. Under a field or an element anywhere
  else, as the target of `op=`, or as the receiver of a list's method,
  it rejects it as `notAList`. That needs a place rooted at a call, made
  during inference, whose key is unique to each occurrence.
- `q_err_int_mut_later`: `inc(n[0], "x")` with `n` immutable. The model
  reports `immutablePlace` while it matches the argument, as it does for
  a plain place. The compiler reports the later misfit first, as for a
  setter's subscript.
- `p_drop_first_*`: `eatc(s[1], k)`, where `s[1]` is stored back and `k`
  is copied for a `var` parameter. The copy's source dies before the
  getter of `s` runs: `del KC 0`, `sget 1`. The model runs the getter
  first.

Next: step 4, the rule modelled once. The index into an `Int` as an
operand is modelled, except as an argument of `String` with two
arguments, and so are the stores and the augmented assignments through a
setter, the late getters passed `mut`, the stores into an `Int` that is
itself a late getter, and `op=` through a getter that returns a mutable
reference. So are the write-backs of every call form, which keep what
they read again alive until they run, the order in which temporaries die
when a call raises, a struct subscript as an overloaded call's `mut`
argument or as a method's receiver, and a reference getter with no setter
under a field or an element of the target of `=`. What remains is
listed above: the literals of one `Int`, the references that a late
getter invalidates, the owners that die in a nested index, the stores
through a struct's element read late, a reference getter's element
outside the target of `=`, the sources of copies that die before a
getter stored back runs, and a misfit after an immutable `Int` element.

## Folded issues

On 2026-12-17 these single-program issues were closed into this feature. Each `iNNNN` program is the issue's own example, recorded later with the rest.

- #308, Read the places of a literal nested in a literal operand late: `i308_1` to `i308_6`: its two examples recorded on the pin, where the first now runs and the second compares lists with `==`, as the literal no longer converts to an array of arrays and a list has no `>`, and four programs around them
- #1131, Destroy a value before a late getter that shares its literal with a direct read: `i1131`
- #1452, Read a place in a one-element literal in turn with late subscripts: `i1452`
- #1463, Reject a place that a late getter invalidates in calls and operators: `i1463_1` to `i1463_7`. The variant whose getter empties the list is left out, as it does not finish
- #1464, Keep a one-element literal apart from the place it reads: `i1464_1`, `i1464_2`
- #1532, Copy and move one place in the same literal: `i1532.mojo.held`
- #1533, Keep what a returned reference in a late getter's index points into: `i1533.mojo.held`
- #1539, Build a literal that a returned reference points into when the call reads its arguments: `i1539`
- #1541, Accept a move in the index of a subscript read late after a literal that reads the place: `i1541`
- #1550, Read what late getters refer to once all of them have run: `i1550`
- #1566, Read every index into an Int after the value of an assignment: `i1566_1`, `i1566_2`
- #1574, Destroy what a list index last uses when a call returns the index by reference: `i1574`
- #1576, Destroy the holder of an assigned element before the arguments when both are parameters: `i1576`, moved to the destruction feature (#1592)
- #1577, Call the getter of a late index twice when its struct has a setter: `i1577`

A `.mojo.held` program is one that the model accepts but whose
elaboration it then rejects, so the suite's elaboration recheck, which
reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.
