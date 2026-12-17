# Destruction in the type pass

These results hold in a quiet state (`TypeCleanup.Silent`) outside the
instantiation phase. A state is quiet when its point is unreachable, or
when the type phase runs without every check on. In reachable code, a
sub-check that turns every check on, such as the one for an `Int`
element that the model had before #1538, is not quiet. In a quiet state, ownership history never rejects
a strict or conditional destruction of a typed, writable root or named
field that is not a local reference (`TypeCleanup.silent_drop`). Any
sequence of such strict destructions, repeats included, keeps every
visible declared type and access mode in both directions. Only variable
records change (`TypeCleanup.end_schedule`).

The read and copy results relate a source check in one state to a check
in another state, which keeps every visible declaration of the first and
may add bindings (`Extends`). So they chain after earlier destructions.
An accepted source read of a field path, by value or through a local
reference, gives its original type after such a sequence when the
implicit-copy setting agrees (`TypeCleanup.after_releases`). An
accepted explicit copy of a field path keeps its type unchanged in the
other state (`TypeCleanup.copy_read`). So does its actual last-use
transformation (`TypeCleanup.copy_fields`, #38), when its last-use
storage is destructible in the target state. That storage is the owned
slots of the copied place that are not live after the copy.

`TypeCleanup.wrapped_operation` covers non-binary operations, and calls
only with an empty before-call schedule. The cases below extend it (#38).
The state results keep the shape of the state (`TypeCleanup.Same`): the
bindings keep their names, declared types and access modes position by
position, and nothing else changes. That is stronger than `Extends` both
ways, and it is what the joins of short-circuit paths need. A block of
destruction statements keeps the shape up to the changes that each
statement records (`TypeCleanup.Kept`), and `TypeCleanup.logic_drops` is
two equations between checks that share their operand check
(`TypeCleanup.operandCheck`).

- In-place replacement through a local reference: a schedule may
  destroy the assignment's target through the reference once, among
  destructible places (`TypeCleanup.Schedule`, `TypeCleanup.end_target`).
- Before-call schedules: `TypeCleanup.pre_call` and
  `TypeCleanup.pre_method` hold when every argument the callee borrows at
  entry is readable and overlaps no replaced place (`TypeCleanup.Borrows`).
  `TypeCleanup.wrapped_call` then gives the call's type with all its
  destructions. `Borrows` is a condition on one state: the locations
  that any operand reports, and whether it may be changed through, are
  the same in every state of the same shape, and reporting them changes
  neither (`TypeCleanup.locsOf_agrees`, `TypeCleanup.locOfAs_agrees`,
  `TypeCleanup.lateCall_agrees`).
- Binary operations: an arithmetic operation or comparison with
  destructions is the same operation followed by its schedule
  (`TypeCleanup.arith_drops`, `TypeCleanup.arith_wrapped`). A
  short-circuit operation differs from the unwrapped one only in its
  lifetime check (`TypeCleanup.logic_drops`), whose destructions keep the
  shape when the right operand does (`TypeCleanup.logic_quiet`).
- Conditional destructions: a block of strict and conditional destruction
  statements keeps the shape up to the statement's changes
  (`TypeCleanup.drop_block`).
- The check of an `Int` element, which turned every check on until #1538
  removed it: it accepted and
  kept the state when the place has no such element
  (`TypeCleanup.elem_plain`, kept across destructions by
  `TypeCleanup.plain_same`), or when the rerun with every check on fails
  only in a later phase (`TypeCleanup.Excused`, `TypeCleanup.elem_excused`).

These results take statement-level facts as hypotheses: the operands
accept and keep the shape, the arguments borrow safely, and the rerun of
an `Int`-element check is excused in the elaborated state. They are not
discharged: the human ruled on 2026-12-07 that the general case is tested, not proved (ADR-2026-12-07-0953). The plan was an induction over expressions and
statements, with the reachable flow analogue, which needs initialization and lifetime
facts. The induction follows the two passes of elaboration: the first
adds hidden cells, related by `TypeCleanup.Erased`, and the second only
wraps operations in releases, at the positions that `TypeCleanup.Wraps`
gives ([hidden-cells.md](hidden-cells.md)). The rerun's excuse splits by phase. An instantiation-phase excuse,
a constant index out of range, depends on declared types and constants.
A flow-phase excuse depends on ownership records that elaboration
changes, so it is a hypothesis tied to the source's flow tier, not a
type-pass fact.

The induction must follow every place where the checker inspects the
form of an operand, since elaboration wraps operations in releases
(`withDrops`) and names temporaries (`temp`). One such place was a
counterexample: `typeArg` typed a call by reference only when it was
unwrapped, so the index of a struct's subscript that called a function
returning a reference to a value that is not implicitly copyable passed
`checkSource` and failed `checkElaborated` with `implicitCopy` when a
value died at that call (`c[pick(k, r)]`). The pinned compiler accepts
it at every level. `typeArg` now decides by `callForm`, which sees through
the releases (`MojoGrimoireTest/Check/GetterArgs.lean`). `refTarget` was
another: it rejected a `ref` binding or a returned reference to a wrapped
call with `notAReference`, and now sees through the releases
([References to calls with releases](ref-targets.md)).
