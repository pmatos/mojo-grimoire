# Feature: operand order

The first feature taken through the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers the order in which one operation, such as a call, a method call,
an operator, `print`, a construction or an assignment, evaluates, moves,
copies and reads its operands. Destruction then follows the rule of
another feature: a value dies right after the last step that uses it.

## Rule

This rule explains the recorded result of every probe in this folder,
but the `r_ref_getter*` probes, listed under Status. The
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
(`r_ref_index_elem*`, `r_mi_refcall*`). A literal passed `read` or `var`
is built when its getter runs, so a getter before it invalidates the
references in it (`g_l_*_lit_*`, `g_l_*_xim_*`). A store `s[I] = V` takes
its index as the getter of `s` takes it, whatever its setter takes
(`r_set_conv_*`, `r_set_ref_lit*`).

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
  value with only `__radd__` is `typeMismatch` (`j_radd_*`). A `String`
  key that the getter takes `var` is used up there, so the setter's use
  of it is `uninitializedUse`, whether it is moved with `^` or the
  temporary of a call (`j_varkey_move`, `j_varkey_call`). An `Int` key is
  copied, so the setter gets it too (`g_i_var_*_opeq`). A key the getter borrows is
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

[PROBES.md](PROBES.md) says what the probes of each prefix test.

## Status

Every probe is recorded, and the rule above explains each result. The
model agrees on 570 of the 627 probes. It is behind on 57, which step 4
of the loop is to model:

- `f_str_two_NG_C`: an index into an `Int` as an argument of `String`
  with two arguments. The model reads it in step 1, before the call
  beside it changes `k`.
- `r_lit_untyped*` and `r_listinit_lit*`: `var w = [m[xs], xs[0]]` or
  `List[Int]([m[xs], xs[0]])`, a literal with no type. The compiler
  builds it as an operand, so the getter invalidates `xs[0]`; the model
  takes its elements one by one, as for a `var` with a type
  (`r_lit_var`), and accepts it. It rejects the reversed order, which
  the compiler runs. `r_listinit_lit.mojo.held` waits as a held program:
  the model accepts it but rejects its elaboration.
- `r_ref_getter*`: a late getter passed `ref`. The model rejects it as
  `implicitCopy`, even on its own, as in `rf(m[xs], 1)`, which the
  compiler runs (`r_ref_getter_alone`). Beside an element of the list
  that its getter changes, the compiler reports `invalidatedReference`,
  also in `rf3(xs[0], m[xs])`, where `rf3` copies `xs[0]` into a `var`
  first, so the rule above does not say when such a getter runs.
- `r_opeq_ref_lit*`, `r_recv_ref_lit` and `r_set_mi_getter`: `op=` on
  a late getter with a literal `ref` index, a method of its result, and a
  store through a getter whose index is a late getter, are `notAList` in
  the model.
- `r_two_index_*`: `gv[xs[0], m[xs]]`, a subscript with two indices, is a
  syntax error in the model (#1386).
- `g_i_read_ref_get_st_get` (`notAList`), `g_l_ref_read_glit_opeq`
  (`typeMismatch`): a store or `op=` through a getter whose index is a
  late getter or a literal holding one. `g_i_var_*_opeq`: `op=` through
  a getter that takes its index `var`, which the model rejects.
  `g_i_mut_read_call_opeq`: a call as an index that the getter takes
  `mut`, which the compiler rejects as not mutable and the model runs.
- `r_set_conv_ref_mut_call` `inca(mx[f(k)], 2)` and
  `r_set_conv_ref_mut_int` `mx[k[0]] = 1`: a value call or an element
  of an `Int` as an index that the getter takes `ref` and the setter
  `mut`. The compiler rejects them as `immutablePlace`; the model runs
  them.
- `r_getter_by_name_index` (`notAList`), `r_iter_getter_index`
  (`unknownVariable`) and `r_int_index_beside_mut`
  (`incb(ys[0], k[m[ys]])`, `invalidatedReference`): the compiler runs
  them. In `r_move_beside_getter`, `twod(md[gd[1]], dd^)`, the model
  destroys the moved `dd` at the end of the function, not in the call.
- `r_set_conv_read_ref_written`: `ma2.__setitem__([ys[0]], m[ys])`, the
  setter called by name with a literal it takes `ref`. The compiler
  builds the literal in its turn and runs it; the model rejects it.
- `r_field_lit_*`, `r_bind_getter_ret` and `r_list_getter_elem*`: a
  field of a late getter's result, a `ref` bound to it and an element of
  a list it returns are `notAList` in the model.
- `g_i_ref_read_get_opeq`: `mr[[m[ys]]] += ys[0]`, `op=` through a
  late getter with an index taken `ref` that holds a getter. The
  compiler's setter stores it back through the same index, so `m[ys]`
  runs once; the model builds the literal again, and calls the getter of
  `m` a second time.
- `r_self_getter_store.mojo.held`: `print(gm[mip[ys[0]]])`, where the
  getter of `gm` takes `mip[ys[0]]` `mut`. The compiler stores the index back
  through the setter of `mip`; the model leaves the store out, and
  rejects its elaboration, so it waits as a held program.
- `r_inner_setter*`: `m[sl[0]]`, where the getter of `m` takes `sl[0]`
  `mut`. The compiler stores the temporary back through the setter of
  `sl` once the getter of `m` has run, before the operation runs; the
  model never stores it back, and rejects the elaboration of the programs
  it accepts, so both wait as held programs (`.mojo.held`).
- `i1464_1`: the model does not keep a one-element literal apart from
  the place it reads, and reports `argumentExclusivity`.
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
argument or as a method's receiver, a reference getter with no setter
under a field or an element of the target of `=`, and the references
that a getter invalidates while they are in use. What remains is listed
above: the literals of one `Int`, the literals with no type, the late
getters passed `ref`, the store back of a getter passed `mut` as the
index of another, the owners that die in a nested index, the stores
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
