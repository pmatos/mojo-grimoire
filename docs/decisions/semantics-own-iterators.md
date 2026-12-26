# Current decisions: loops over a program's own iterators

This page continues [semantics.md](semantics.md) with `for x in r` where `r` is
a struct of the program. The rule here is the one that the probes of
[own-iterators](../../tests/sweep/own-iterators/README.md) gave (#2047), and
that page has the evidence.

- **The loop is the one written out by hand.** `r.__iter__()` is called once,
  and `__next__` of what it gives before each round, in a `try` whose handler
  leaves the loop. Inference lowers it to these statements
  (`TyEnv.ownLoop?`), so that conventions, deaths and flow follow from the
  rules of the statements. A comprehension uses the same lowering.
- **The element** lies in a hidden variable until the name of the loop takes it,
  which runs no move initializer when the body reads the name. Otherwise it is
  what a loop over an owned list does (`nameElement`).
- **A `__next__` that returns a reference** gives its address to the hidden variable, and
  the name of the loop stands for the place there (`TyEnv.referredElement`). So a
  read, a change and the deaths follow from the rules of references. A temporary that
  the iterator refers to is kept in a hidden variable of its own.
- **`else`** stands before the `break` of that handler (`asksFirst?`).
- **`StopIteration`** is a struct of the library, declared where the program names
  it or calls `next` (`stopSource`). `next` of a range raises it then. In another
  program no error of an iterator can be seen (`stopTy`).
- **No trait is needed** for a loop. `next(it)` and `iter(r)` are method calls
  where the struct declares `Iterator` or `Iterable`. A struct that declares one
  of them needs its member and its method (`iterationTraits`):
  `traitConformance`.
- **`comptime IteratorType[…, o: Origin[…]] = It`**, with no mention of the
  origin after the `=`, is read as a member without parameters
  (`withoutOrigins`).
- `__iter__` and `__next__` may have overloads. A receiver that is `r^` or the
  value of a call counts as given away when they are compared.

- **`List(r)`** is the loop too, before the statement that holds the call (`BodyScope.gatherOwn`), after a first
  `__iter__` whose result is dropped. The two moves on the way to the list are written only for a type whose move initializer the
  program can see. Rejected: a constructor of the library written in Mojo, since the model has no functions over any `Iterable` yet (#2057).
- **`comptime IteratorType[…, o: Origin[…]] = It[o]`** is read as `= It` when the program never asks for the member
  (`openMember?`). A member with an origin for its parameter would need types that depend on one (#2057).

Left for later: `enumerate` and `zip` over such a struct, and loops in a function whose type parameter is
`Iterable` (#2057).

A `__next__` that raises anything but `StopIteration` is outside the subset, since
the compiler destroys an error that was never made
([issue-2047-loop-error](../conformance/compiler-bugs/issue-2047-loop-error.json)).
