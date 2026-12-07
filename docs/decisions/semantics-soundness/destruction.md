# Destruction

Issue #35 widens the proved fragment to destruction: the drops that
elaboration inserts, `__deinit__` with the fields of `self` destroyed one
by one, and the order of destruction. The work lands as a sequence of PRs,
planned on #35. Elaboration inserts the same drops whether or not a
struct has a destructor. #34 proves that each drop finds a whole value,
for structs with no destructor; #35 proves that running the destruction
there is safe when it runs code. This page records what each PR proves.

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
- An unconditional drop of a place that holds nothing is stuck, and so is
  a read of it (`destroyed_once`, `read_destroyed`). A run that is never
  stuck therefore destroys no value twice and reads no value after its
  destruction.
- `SafeDestructors prog W fuel`: every destructor runs safely with less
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
types (`Wholes`). The value relation of #34's struct steps is one.
`MojoGrimoireTest/Soundness/Destructors.lean` puts the results together:
destructors whose bodies are `pass` statements are safe at every fuel, so
destroying a struct with such a destructor and struct fields with
destructors of their own is safe.

The results serve #34 step 5, which proves for structs with no destructor
that every inserted drop finds a due place, and #35 steps 2 to 8. The plan
on #35 says which step uses which.
