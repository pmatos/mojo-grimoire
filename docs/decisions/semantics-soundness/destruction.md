# Destruction

Issue #35 widens the proved fragment to destruction: the drops that
elaboration inserts, `__deinit__` with the fields of `self` destroyed one
by one, and the order of destruction. The work lands as a sequence of PRs,
planned on #35. Elaboration inserts the same drops whether or not a
struct has a destructor. #34 is to prove that each drop finds a whole
value, for structs with no destructor (its step 5); #35 proves that running
the destruction there is safe when it runs code. This page records what each PR proves.

## Step 1: destroying places and running destructors

It admits no new program and changes no pinned statement. Its results
are about the interpreter, for any program:

- A place of the store is a cell or a part of one (`partAt`). A change
  *spares* what is outside some places when every other part stays the
  same (`Spares`), and *clears* them when, in addition, each of them holds
  nothing (`Cleared`).
- A place is *due* when it holds a value whose destruction is safe and
  spares the whole store, or holds nothing and the drop is conditional
  (`Due`). Destroying a due place clears it (`destroyDue`). The same holds,
  for places that share no part, for an operation's drops (`dropAllDue`),
  for a run of drop statements at the start of a block (`dropsThen`), and
  for what a function still owns when it returns (`destroyOwnedDue`).
- An unconditional drop of a place that holds nothing is stuck, once there
  is fuel for it, and so is a read of it (`destroyed_once`,
  `read_destroyed`). A run that is never stuck therefore never drops or
  reads an emptied place. A second destruction of a struct with a field
  already destroyed is stuck for another reason, a partly built value,
  which these lemmas do not state.
- `SafeDestructors prog W fuel`, an assumption of the results: every destructor runs safely with less
  fuel from a complete value of its struct in `self`'s cell, and spares
  everything outside that cell. This is the analogue of `SafeCalls` for
  functions. Under it, destroying any complete value spares the whole
  store, whatever its destructors print and allocate (`destroyComplete`).
  A program with no `__deinit__` meets it at every fuel
  (`SafeDestructors.none`).
- Drops of distinct declared fields of `self` at the start of a
  destructor's body clear those fields and leave the others as they were
  (`destructorEntry`). The drops that elaboration puts there are such drops
  (`elabDeinit_passes`, for bodies of `pass` statements).

`W` is any relation of complete values whose fields have their declared
types (`Wholes`).

`MojoGrimoireTest/Soundness/Destructors.lean` puts the results together:
destructors whose bodies are `pass` statements are safe at every fuel, so
destroying a struct with such a destructor and struct fields with
destructors of their own is safe and spares the store.

The results serve #34 step 5, which proves for structs with no destructor
that every inserted drop finds a due place, and #35 steps 2 to 8. The plan
on #35 says which step uses which.

## Whole struct values and call temporaries

This step admits no new program and changes no pinned statement. The whole
values of #34 (`WholeValue`) satisfy `Wholes` (`WholeValue.wholes`), so
`destroyComplete` applies to them: under `SafeDestructors`, dropping a whole
value clears its place and spares every part of the store apart from it
(`WholeValue.destroyRef`). When a temporary was allocated after the caller's
original store and that store survived the call, dropping the temporary
spares the original store too, even if the call or the destructor allocates
more cells (`WholeValue.destroyTemporary`).

The next steps of #35 use these results: the cleanup of struct temporaries
at calls, then the bodies of destructors.

## Branch joins keep initialization exact at every part

This step admits no new program and changes no pinned statement. Where
two paths join, the checker records as uninitialized each part that
either path left uninitialized (`Check.joinUninit`). For any part `q` of
a variable, a field or a nested field as well as the whole variable, `q`
is definitely initialized after the join exactly when both paths left
it initialized (`Check.initialized_join`). The scalar result
`Soundness.initialized_join_root` is now the case of the root.

A later step of #35, the joined end check, is to use it: that step is to
prove that if the joined record of a variable may end, so may the record
of each path (risk 1 of the plan on #35). It does not follow from the
two records alone. A record that no run
reaches can fail the end check on one path and pass it after the join,
so the step needs an invariant of the records that a run can reach; the
next section proves it under one.

## The joined end check under an invariant of reachable records

This step admits no new program and changes no pinned statement. It
proves the joined end check of the previous section under an invariant of
the records a run can reach, `Check.PartsLinked`, in new modules under
`lean/MojoGrimoire/Check/`:

- The invariant links the marks of a variable's record. Its uninitialized
  parts are apart, as are its parts that may hold a value, and together
  they cover the variable; each part that may hold a value is a path along
  fields. A part strictly above an uninitialized part is a piece or has a
  moved part between them. A part strictly above a part that may hold a
  value is a piece, has a moved part below it, or is held whole again.
  Parts shallower than `start` do not count, as in `cannotEnd`.
- Declarations and parameters start with it (`PartsLinked.whole`,
  `PartsLinked.blank`, `paramState_linked`). The joins of an `if` and of a
  loop keep it (`PartsLinked.join`, `PartsLinked.joinMay`), and so do a
  transfer out of a part (`PartsLinked.moved`, on `movedPart`) and an
  assignment (`PartsLinked.assigned`, on the record `checkAssign` sets).
  The last two take as hypotheses that the part is a path along fields
  (`ValidPath`) and that each struct names a field once.
- A record with the invariant that may not end makes every record that
  widens it fail too (`cannotEnd_widens`). Hence, if the record after the
  join of an `if` may end, so may each branch's record that has the
  invariant (`mayEnd_join_left`, `mayEnd_join_right`). A loop's join keeps
  the left record's uninitialized parts, so for the body's record
  (`mayEnd_loop_right`, unlike `mayEnd_loop_left`) the result takes as a
  hypothesis that those parts cover the body's. `checkLoop` rejects the
  first pass when they do not; that the second pass meets it too is left
  to the induction below.

The records of a `ref` binding and of the `out self` of a method that is
not `__init__` do not have the invariant, and no rule changes them. These
are facts about each step; the induction over the statements of a body,
which shows that every record a run reaches has the invariant, belongs to
the drops proof of #34 step 5 and to #35 step 3, which use them.
