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

The joined end check, risk 1 of the plan on #35, asks the same of the
end of a variable: if the joined record of a variable may end, so may the
record of each path. It does not follow from the two records alone. A
record that no run reaches can fail the end check on one path and pass it
after the join, so it needs an invariant of the records that a run can
reach; the next section proves it under one.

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
  value is a piece, has a part at or below it moved out, or is held whole
  again.
  Parts shallower than `start` do not count, as in `cannotEnd`.
- Declarations, parameters and hidden temporaries start with it
  (`PartsLinked.declared`, `paramState_linked`, `PartsLinked.refilled`).
  The joins of an `if` and of a loop keep it (`PartsLinked.join`, `PartsLinked.joinMay`), and so do a
  transfer out of a part (`PartsLinked.moved`, on `movedPart`) and an
  assignment (`PartsLinked.assignedRecord`, on the record `checkAssign`
  sets). The last two take two hypotheses: that each struct names a field
  once, which an accepted program does (`accepted_fields_distinct`), and
  that the part is a path along fields (`ValidPath`), which nothing proves
  yet for the paths the checker moves and assigns.
- A record with the invariant that may not end makes every record that
  widens it fail too (`cannotEnd_widens`), provided that the wider record
  moved out nothing at depth `start` or above (`uncut`). Such a move, on one
  branch alone, cuts a deeper one off from an earlier touch, so the joined
  record may end where the other branch's may not. Hence, if the record
  after the join of an `if` may end, so may each branch's record that has the
  invariant (`mayEnd_join_left`, `mayEnd_join_right`). A loop's join keeps
  the left record's uninitialized parts, so for the body's record
  (`mayEnd_loop_right`, unlike `mayEnd_loop_left`) the result takes as a
  hypothesis that those parts cover the body's. `checkLoop` rejects the
  first pass when they do not; that the second pass meets it too is left
  to the induction below.

The records of a `ref` binding and of the `out self` of a method that is
not `__init__` do not have the invariant. Assigning the second whole gives
it the invariant (`PartsLinked.outSelfAssigned`). The induction below
sets aside the first, and the second until it is assigned whole, at a
join where only one path assigned it too. These are facts about each
step; the induction over the statements of a body, which shows that every
other record a run reaches has the invariant, belongs to the drops proof of #34 step 5 and to #35 step 3,
which use them. It must also prove `ValidPath` for each moved or assigned
path, and the loop's cover for its second pass.

## Step 8a: the order of destruction

The human ruled on 2026-12-09 (#654) that step 8 proves the order of
destruction, in two PRs. 8a admits no new program and changes no pinned
statement. `Soundness/DestroyOrder.lean` states, over the whole machine
(`RunsAs`), so that the order shows in the lines that destructors print:

- Each way of destroying several values runs its destructions one at a
  time, in the order of its list, each from the machine that the one before
  it leaves (`InOrder`): an operation's drops (`dropAllOrder`); what a call
  made, the last made first, after the write-backs of the elements of
  `Int`s passed `mut` (`dropMadeOrder`, `dropMadeOrder_noBack`); a drop
  statement and the rest of its block (`dropStmtOrder`); and what a
  function owns when it returns, in the reverse of its scope's list
  (`destroyOwnedOrder`). That list holds the locals, the last declared
  first, then the parameters in order, so the parameters go first, the
  last first, then the locals, the first declared first. In the programs
  probed, elaboration's drops before each `return` leave nothing for it.
- One destruction takes the value out first, so a destructor runs from a
  machine in which its place holds nothing (`destroyRefOrder`).
- A struct with no destructor destroys its fields in the order the value
  holds them (`fieldsOrder`), which is their declared order for a complete
  value (`declaredFieldsOrder`).

`RunsAs` describes no run that returns, so a block is described from a
drop statement to a rest that is itself described by `RunsAs`.
`MojoGrimoireTest/Soundness/DestroyOrder.lean` derives the printed order
from these theorems and pins the outputs of two programs, checked against
the reference compiler. Which places each list holds, and so the
compiler's order of parameters, made values and locals, is 8b, about
elaboration, after step 3.

## Checking code that does not write a variable keeps its record

This step admits no new program and changes no pinned statement. In a
function with no origin (`sig.origin = none`), a statement whose operands
are *plain* (`Check.Untouched.plainStmt`: integer and boolean literals,
variables and their fields and elements at plain indices, calls, unary
and binary operators of them, and list literals of them that initialize
a declaration) is checked without changing the record of any variable
outside `stmtWrites`: the record of `x` is the same after the check, and
the check only adds variables before the others, none named `x`
(`checkStmt_settles`, `checkBlock_settles`). A scope of such statements
keeps the record of `x` and the names of all the variables
(`checkScope_plain`). A conditional and a loop with a plain test whose
scopes keep them settle `x` (`checkIf_settles`, `checkWhile_settles`).
These build on `checkIf_keeps_visible` and `checkWhile_keeps_visible`,
which keep the record alone and rest on `joinStates_keeps_visible` and
`visible_joinMay`. The statements of the scalar fragment, `ListFunctions.v1`
and `StructFunctions.fieldwise` are plain (`scalarBlock_plain`,
`listBlock_plain`, `structBlock_plain`).

Not plain yet: an assignment to an element or a field, `ref`
declarations and `_ = e` whatever their operands, operands with `^`
transfers, `.copy()`, method calls or strings. So the element changes of
`ListFunctions.v2`, and the list changes that the shared operand grammar
`opStmt` admits (element assignment, `append`, `pop`, the assignment of
a whole list), are not covered.

#34 step 5 (`34-5d-drops`) and #35 step 3 are to build on these results.
The conditional and loop theorems, `checkScope_keeps`, `settles_cons` and
the facts about each step, such as `transferPlace_steady`, apply as they
are. `checkStmt_settles` and `checkBlock_settles` do not apply to those
steps yet: they admit moves, method calls and field writes, which are not
plain, so they are to extend `plainStmt` and the induction to them first.
