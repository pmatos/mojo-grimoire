# Current decisions: semantics, memory with addresses

This page continues [semantics.md](semantics.md) with programs that turn a
place into a number and a number back into a pointer (#1903).

## The design

The values of a program stay typed, in the store, as today. Beside the store,
an *address book* says which address belongs to which place: each entry has a
start, a number of bytes, a type and a place, and says whether the value is
still there. A place gets an address when a program first asks for it. An
address is never used twice, and entries have gaps between them. A pointer
from `Pointer(to=x)` stays a place until it is turned into a number.

A program may ask the system for memory at an address of its choice, as Lojok
does (#1907). So the addresses of values start at 2^45, far above those that
programs choose, and memory at a chosen address may take the place of such
memory that was given back (`AddressBook.addAt`). A program that chooses an
address among those of values is outside the subset.

The sizes and positions of parts are the rule of
[layout](../../tests/sweep/layout/README.md) (#1903), and when a value stops
being there is the rule of
[destruction](../../tests/sweep/destruction/README.md) and
[lifetimes](../../tests/sweep/lifetimes/README.md) (#1592).

Memory read at another type is the last step of a path in the store
(`Interp.Window`): it lists the numbers that the bytes belong to. So a `ref` to
such a part, an in-place operator and an assignment work as they do for a
field. Only numbers, `Bool` values and structs and arrays of them have bytes.
What the layout leaves unused has none, so reading it is outside the subset.

The elements of a list have an entry of their own, which the list names. They
keep their addresses when the list moves, and get new ones when its capacity
changes. The bytes of a String have an entry for each place that a String is
at. Mojo lets a copy share the bytes of its original and keeps short texts
inside the variable, and the model says neither (Appendix A of the
specification).

A result `-> ref[MutUntrackedOrigin] T` keeps the name of the origin in the
function's declaration, where a parameter's name would stand
(`Core.untrackedResults`). No parameter can have that name, so every rule about
origins finds that the reference tracks nothing.

The human chose the address book on 2026-12-23. Rejected: addresses as mere labels of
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

## A place that a running function holds

While a function that is not inlined holds an argument, the default build takes
for granted that no address reaches it, so a write through one may be lost.
What such a program prints depends on what is inlined, and the build at -O0
shows the write. The model shows it too. It has no rule for these programs, and
they are not recorded (*Left out* in [layout](../../tests/sweep/layout/README.md)).
