# Current decisions: iterators as values

This page continues [semantics.md](semantics.md) with an iterator of the
library that a variable holds, `var it = enumerate(xs)`. The rule is the one that
the probes of [iterator-values](../../tests/sweep/iterator-values/README.md)
gave (#1825), and that page has the evidence. Loops over a struct of the
program with an iterator of its own are in
[semantics-own-iterators.md](semantics-own-iterators.md).

- **An iterator is a struct of the library, written in Mojo.** `IteratorSource`
  has the text of each kind, with the variables between that make an element move as often as the compiler
  moves it. `iteratorDecl` makes the struct for the types that a program
  uses. So copies, moves, deaths, references and errors are those of the statements in the text, and no
  value, expression or rule of the interpreter was added. Rejected: a value of its own for each kind of
  iterator, which needs a rule for every method in the checker, in elaboration and in the interpreter.
- **Its type names what it holds**, such as
  `_Enumerate[_ListIter[Pointer[List[Int], …]]]`, and the pointer in it names its origin as in
  [semantics-pointers.md](semantics-pointers.md). So the iterators over two lists have two types, a change that
  invalidates a reference is found by the rules of pointers, and an iterator that owns elements is known by its name
  (`ownsElements`). A range is written without the sign that hides its name (`_StridedRange[Int]`), since a name with that sign could not be read back.
- **A loop still takes the steps itself** when its head makes the iterator from lists, arrays, ranges and views
  (`TyEnv.steps`). That was there first, it is faster, and it needs no declaration. The two give the same output; the loop goes over the
  value only when one of the iterables is an iterator that a variable holds, a collection or an `Optional`,
  or when the steps have no such call (`TyEnv.walkedSource`). Rejected for now: only the value form, which
  makes each loop over `enumerate` declare two structs.
- **A loop over references** (`TyEnv.referenceLoop?`) asks `$more` and `$show`, not `__next__` in a `try`, so
  that `for ref` changes the list. Any other is the loop over an iterator of the program (`TyEnv.ownLoop?`).
- **What an iterator points to must have a place.** `cycle(f())` and `f().values()` give their value to a hidden variable before the
  statement (`TyEnv.walkedValues`), as a pointer to such a value does.
- **`product` of three or four** is `product` of the first and of the rest, with a struct around it that makes one tuple of the two
  (`flatIterSource`).

- **An iterator over a text holds a view of the text that is left** (`TextIterSource`), of a type that names
  the origin, or a `StaticString`. It asks the text for two things that no program can name, its first part and the
  number of its parts (`IterOp`), and cuts the first part off by a slice. So `next()`, `peek_next()`, `nth` and the
  bounds are Mojo text, and a change of the text invalidates the iterator, its parts and its `Optional`s by the rules of
  held views. This replaced an iterator type of the text operations, for which each method was a case in
  the checker and the interpreter. A loop or `List` over `s.codepoints()` itself still takes a list of the parts
  (`iterPieces`), which is faster. In `enumerate` or `zip` the iterator makes the tuples, since the type of a tuple names
  the origin of the view in it.
- **The parts only read the text**, also where the program could change it: `StringSpan` has an origin that only reads.

- **A function that is given iterators copies or moves them after it has all arguments.** The struct therefore has two more
  initializers, one for each version of the function (`functionInits`), beside the plain one, which gets iterators that are already its
  own. The text of these says how often each iterator moves. Rejected: to write the copy at the
  call, since it then dies, and prints, before the other arguments are evaluated.
- **`zip` holds a pointer to each iterator that it copies** (`borrowedIterator?`), since the compiler names their origins in its type:
  they live as long as the `zip`, and may still be used.
- **The hidden tuple of a round has its own place in the order of deaths** (`takenAfter`). Rejected: to declare the variable before the tuple,
  which would change what each may refer to.

- **An `Optional` is given to a function as it is.** The initializer that takes it makes the iterator, from a copy or from the value that
  it owns, so all arguments are there before the first copy. `zip` gets a pointer to the `Optional` that it copies, as to an iterator (`ZipPart`).
- **How long a loop needs its iterator is decided from its body** (`LoopRounds`), before elaboration: a loop that never uses its name
  takes positions and no references (`ForLoop.counting`), and one that runs a single round lets go of what the iterator holds once the
  element is there (`ForLoop.asking`). Rejected: a rule for this in the order of deaths, which sees only the hidden variables and not which of them
  belong to one iterator.
- **A tuple that a loop owns is taken apart or stays whole**, and the names in scope say which (`wholeMark`): one plain name among its parts is
  enough to keep it. Each tuple inside another is decided by itself, as the compiler does.
- **The result of a call that may raise moves once more when nothing uses it** (`shiftedDrop`, `endsBefore`), in elaboration, where the points of destruction
  are known. The theorem that elaboration leaves the program as it was covers this move, since its variable is a temporary.
- **A program that gives an iterator to a function of its own with type parameters is read as compile-time code** (`iterates`), as
  one with pointers is: the type of the iterator names places, and the copy of the function for that type must not. The test looks at the
  text alone, so it costs nothing for other programs.

Left for later: functions with a parameter `I: Iterator` (#2057), and the order in which some values without a name die (#1594).
