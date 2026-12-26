# Operand order: status

The probes on which the model is behind the compiler, for the rule in
[README.md](README.md).

The model agrees on 665 of the 682 probes. It is behind on 17, which step 4
of the loop is to model:

- `back_into_*`, `r_ref_getter_index_origin_mut` and
  `r_set_conv_store_readonly_ref`: a getter that returns a reference into
  its index, not into its receiver (`-> ref[i] Int`). What takes the
  element `mut` changes the index in place, and no setter runs. The model
  stores the element through the setter, or rejects the program as
  `immutablePlace` where the receiver is only read.
- `f_str_two_NG_C`: an index into an `Int` as an argument of `String`
  with two arguments. The model reads it in step 1, before the call
  beside it changes `k`.
- `r_listinit_lit_rev`: `List[Int]([xs[0], m[xs]])`, a literal with no
  type as the argument of `List`. The compiler builds it as an operand
  and runs it; the model rejects it as `invalidatedReference`.
  `r_listinit_lit.mojo.held` waits as a held program: the model accepts
  it but rejects its elaboration.
- `r_ref_getter_var`: `rf3(xs[0], m[xs])`, where the getter of `m` changes
  the list and `rf3` copies `xs[0]` into a `var` first. The compiler
  reports `invalidatedReference`, so the rule above does not say when such
  a getter runs. The model runs the program.
- `r_int_index_beside_mut`: `incb(ys[0], k[m[ys]])`, which the compiler
  runs, is `invalidatedReference` in the model.
- `r_lit_untyped_move_then_read`: `var l = [s^, s]`, which the compiler
  runs, is `uninitializedUse` in the model.
- `r_self_getter_store.mojo.held` and `r_inner_setter*`: `gm[mip[ys[0]]]`
  and `m[sl[0]]`, where the outer getter takes the index `mut`. The
  compiler stores it back through the inner setter. The elaboration of
  these programs is rejected, so they wait as held programs.
- `i1452`: a literal `[k]` of one `Int` is built in its turn, before a
  later getter changes `k`. The model reads it as it reads `k`, after
  the getters.
- `i1541`: a literal that reads `c`, then a move of `c` in the index of
  a later getter. The model rejects the program as a use of an
  uninitialized value.
- `i1574`: what a returned reference in the index of an assigned element
  points into dies before the value is evaluated. The model destroys it
  after the value.
- `n_nest_del`: `n[t[d.v]][0] = 3`, where `d` dies once its field is
  read, before the getter runs again to store the element back. The
  model keeps `d` until after the store. With one `Int` level, as in
  `j_del_N`, it agrees.
- `q_err_int_mut_later`: `inc(n[0], "x")` with `n` immutable. The model
  reports `immutablePlace` while it matches the argument, as it does for
  a plain place. The compiler reports the later misfit first, as for a
  setter's subscript.

Next: step 4, the rule modelled once. The index into an `Int` as an
operand is modelled, except as an argument of `String` with two
arguments, and so are the stores and the augmented assignments through a
setter, the late getters passed `mut`, the stores into an `Int` that is
itself a late getter, the source of a copy, which dies before a late
getter beside it runs (`p_drop_first_*`), and `op=` through a getter that returns a mutable
reference. So are the write-backs of every call form, which keep what
they read again alive until they run, the order in which temporaries die
when a call raises, a struct subscript as an overloaded call's `mut`
argument or as a method's receiver, a reference getter with no setter
under a field or an element of the target of `=`, and the references
that a getter invalidates while they are in use. What remains is listed
above: the references into an index, the literals of one `Int`, the
literals with no type, a late getter passed `ref` beside an element that it
changes, the owners that die in a nested index, and a misfit after an
immutable `Int` element.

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
