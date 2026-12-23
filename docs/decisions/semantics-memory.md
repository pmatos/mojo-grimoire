# Current decisions: semantics, memory with addresses

This page continues [semantics.md](semantics.md) with programs that turn a
place into a number and a number back into a pointer. The model does not have
them yet (#1903). What is below holds for the work that adds them.

## The design

The values of a program stay typed, in the store, as today. Beside the store,
an *address book* says which address belongs to which place: each entry has a
start, a number of bytes, a type and a place, and says whether the value is
still there. A place gets an address when a program first asks for it. An
address is never used twice, and entries have gaps between them. A pointer
from `Pointer(to=x)` stays a place until it is turned into a number.

The sizes and positions of parts are the rule of
[layout](../../tests/sweep/layout/README.md) (#1903), and when a value stops
being there is the rule of
[destruction](../../tests/sweep/destruction/README.md) and
[lifetimes](../../tests/sweep/lifetimes/README.md) (#1592).

The human chose this on 2026-12-23. Rejected: addresses as mere labels of
places, which cannot give a pointer into the middle of a list or read a number
as bytes; and all memory as bytes, which would rewrite how every value is
stored and slow down programs that use no address.

## A use after the value has gone

A read or a write through an address whose value has died, was moved away or
was freed stops the run with an error of the model's own, which names the
address and what was there (ADR-2026-12-23-0624). The compiler gives whatever
the memory holds, so there is nothing to agree with. This is the one exception
to the rule that the model never invents a behaviour. The human ruled it on
2026-12-23. Such a program enters neither the suite nor the sweep.

Rejected: giving the old value back, which the default build often does not,
and exit 3, since the program is in the subset.
