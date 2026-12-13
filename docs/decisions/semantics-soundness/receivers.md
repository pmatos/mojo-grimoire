# Initializers and destructors

The receiver of an explicit `__init__` or `__deinit__` has its own rules.
`out self` is built field by field and must be whole when the initializer
returns. `deinit self` is destroyed field by field (#38, step 6).

## Initializers of structs without fields

The pinned compiler accepts `pass`, a bare return in a branch and a
read of `self` before any assignment in such an initializer (#161).
Moving `self` out without replacing it gives `uninitializedAtExit`.
A recursive assignment `self = E(False)` guarded by a Boolean destroys
the old receiver before the new one reaches its caller.

In `bodyStates` the `out self` of `__init__` therefore starts whole
when its struct declares no fields, with the same obligation at exit.
This agrees with the value allocated by `emptyStruct`. The receiver is
still constructing. Other output parameters retain their entry rules.

## Destructors of pass statements

Elaboration drops each direct field of `self` that needs a drop as a slot
of its own, before the body when it is not live on entry to the body.

- After any set of distinct direct fields is destroyed whole, `self` is
  `Fieldwise`. Such a `self` allows a further direct field to be
  destroyed, and may always end under the destructor's rule
  (`ReceiverPreservation.drop_field`, `fieldwise_moved`, `fieldwise_end`).
- The preamble passes from the real entry state of every destructor,
  whatever its body keeps alive, and leaves `self` fieldwise
  (`deinit_entry`).
- In an accepted program a struct's name finds it, and its fields have
  distinct names (`accepted_struct`).

A destructor of `pass` statements therefore has the same verdict after
elaboration, folded or not (`deinit_pass_eq`). The whole-program result
`checkedSource_rechecks_deinits` covers programs with these properties:

- every initializer is implicit;
- every destructor is implicit or consists of `pass` statements;
- free functions and methods are those of
  [the managed-parameter class](managed-program.md).

## Groundwork for arbitrary receiver bodies

The tests of a return split binding by binding, in both directions
(`ExitBinding`, `exit_of_bindings`, `bindings_of_exit`). No slot that an
elaborated initializer owns has `self` as its root (`init_unrooted`).

`init_types`, `init_flow`, `deinit_types` and `deinit_flow` state the
`inits` and `deinits` obligations of `checkElaborated_of_bodies`. They
cover the type and flow passes, not the folded one. Their open premises
are:

- `ReceiverBlocks`, the block simulation that steps 1 to 5 of #38 were
  to deliver; they are not planned since the ruling of 2026-12-07
  (ADR-2026-12-07-0953). It applies to a source block whose return passes where its end
  is reachable, and relates the receivers only where the tests of a return
  apply.
- For an initializer, the frame `KeepsUnowned` inside `ReceiverBlocks`: a
  binding rooting no owned slot keeps its record. The initializer results
  also take `selfOut` (every parameter named `self` is `out`) and `fresh`
  (the body declares no managed slot named `self`). Both follow from an
  accepted signature and the duplicate-name check of an accepted body.
- For a destructor, a relation between the two receivers that carries the
  destructor's tests over. `FieldwiseEnd`, the elaborated `self` destroyed
  field by field, carries them (`deinit_receiver`). It holds in every
  scanned destructor that keeps `self` in place. It fails once `self` is
  moved out whole: `take(self^)` leaves `[]` among the moved parts. If
  `self` is moved in one branch and a field is assigned after the join,
  parts are built from fields. Which relation covers every accepted
  destructor is open.

## Searches

The searches found no counterexample specific to receivers. They covered
the 230 accepted corpus programs with an explicit receiver and 33,262
generated variants: field and sub-field moves, refills, moves of `self`
whole, branches, loops, nested and list fields, `mut` parameters,
references to fields, method calls on `self`, and indexed calls. Every
accepted program rechecks, including the `ref` bindings to a call at which
a field of `self` or a `mut` parameter dies, which needed the reference
targets of [References to calls with releases](ref-targets.md). In the
flow phase, an accepted initializer's final `self` is the same in both
programs.
