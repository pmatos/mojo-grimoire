# Initializers and destructors

The receiver of an explicit `__init__` or `__deinit__` has its own rules:
`out self` is built field by field and must be whole when the initializer
returns, and `deinit self` is destroyed field by field. These results
cover the checks that only receiver bodies have (#38, step 6).

- An initializer's elaboration never destroys any part of `self`: no slot
  it owns has `self` as its root (`ReceiverPreservation.init_unrooted`).
  This takes as a premise that the body declares no managed slot named
  `self`, which the duplicate-name check of an accepted body guarantees.
- A destructor's preamble, which drops each field that needs a drop and
  that the body never uses, passes from the real entry state, and leaves
  `self` destroyed field by field (`Fieldwise`, `deinit_entry`). Such a
  `self` may always end under the destructor's rule (`fieldwise_end`).
- The tests of a return split binding by binding, in both directions
  (`ExitBinding`, `exit_of_bindings`, `bindings_of_exit`), so the
  receiver's tests carry over separately from the other bindings'.
- In an accepted program a struct's name finds it and its fields have
  distinct names (`accepted_struct`), which the preamble needs.

A whole-program result follows for programs whose destructors are implicit
or consist of `pass` statements, with the functions and methods of the
managed-parameter class (`checkedSource_rechecks_deinits`).

For arbitrary receiver bodies, `init_types`, `init_flow`, `deinit_types`
and `deinit_flow` give exactly the `inits` and `deinits` obligations of
`checkElaborated_of_bodies` from `ReceiverBlocks`, the statement simulation
of the block that steps 1 to 5 of #38 deliver. It applies to a source
block whose return passes where its end is reachable, and relates the two
receivers only where the tests of a return apply.

- For an initializer the simulation needs only the receiver-agnostic frame
  that every binding rooting no owned slot keeps its record
  (`KeepsUnowned`). `self` roots none, so it is the same in both programs
  and its tests carry over (`init_receiver`).
- For a destructor it needs that the elaborated `self` ends destroyed field
  by field (`FieldwiseEnd`). Such a `self` passes the destructor's tests,
  whatever the source's `self` was (`deinit_receiver`).

Proving `ReceiverBlocks`, these two receiver clauses included, is the
statement simulation that remains in #38.

The searches found no counterexample specific to receivers. They covered
the 2,753 corpus files with an explicit receiver (230 accepted) and 30,762
generated variants: field moves and refills, sub-field moves, branches,
loops, nested and list fields, `mut` parameters, references to fields,
method calls on `self`, `Int` and list conditions, and indexed calls. Every
accepted program rechecks except the `notAReference` family of `refTarget`,
which is already tracked on #38. The final records were compared body by
body in both phases:

- In every initializer whose source body passes, `self` is the same in both
  programs.
- In every destructor whose source body passes in the flow phase,
  elaborated `self` is destroyed field by field.
- Every destructor block that fails only after elaboration belongs to a
  source body that is rejected at its return.
