# Feature: list patterns left of an assignment

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). A list
pattern takes the elements of a sequence apart: `var [a, *b] = e`, `[a, b] = e`,
and `for [a, b] in xs`. [match-patterns](../match-patterns/README.md) holds the
same pattern in a `case`, where a wrong length means that the case does not
match.

## Rule

1. **The value.** `e` is evaluated and held first: a variable or another place
   by reference, anything else as a value of the pattern's own. It is a list, an
   array, a span, or a type of the program's own with `__len__` and
   `__getitem__` (`la_split`, `la_span`, `la_custom`). A list literal
   is an array (`la_lit`).
2. **The length** is compared next. When it differs, the statement raises an
   `Error` with the text "list pattern does not match value length" (`la_wrong`,
   `la_wrong_few`, `la_wrong_set`), so it must stand where an error may be
   raised, even as `[*a]`, which matches any length (`la_noraise`,
   `la_star_only_nr`). That holds for an array too, whose length is known.
   A type of the program's own is asked for its length once, and once more after
   the test when the pattern has a `*` (`fa_*`, `ea_sidx`). A number is a list of
   itself, and a range or a vector a list without slices, for which any `*`, `*_`
   included, is `typeMismatch` (`jb_*`, `ma_*`). A tuple has no subscript for a
   pattern: `unknownAttribute` (`la_tuple`).
3. **The elements** follow in the order of the text, depth first. Each one is
   copied, so its type must be `ImplicitlyCopyable` (`la_m`, `la_x`). `_` reads
   its element and copies nothing (`la_v_wild`). The value of the pattern's own
   dies after its last element was taken (`la_v_tmp`).
4. **`*b`** is a view of the elements that have no part of their own, which
   cannot be changed (`la_v_star`, `la_starelem`, `la_starset`), but the
   variable `b` can be given another view (`ya_1`, `ya_6`). `*_` takes nothing
   (`la_starwild`), but for a type of the program's own, whose slice is made and
   dropped (`fa_1` to `fa_4`). A pattern may stand after the `*` (`ea_restnest*`). A pattern has at most one `*`
   (`tests/parse/pattern.cases.json`).
5. **`ref`**, before the pattern or one name, binds a reference to the element
   instead of a copy (`la_ref`, `la_refelt`, `lb_reftmp`), and cannot change it
   (`lb_refset`). `ref [a, *b]` is rejected (`lb_refstar`). What a getter gives as a
   value, and a number that is taken for a list of itself, have no place for it:
   `escapingReference` (`fa_5`, `jb_enum`, `place3_*`).
6. **An assignment** `[a, b] = e` stores each element when it is read: the
   element, then the index in the target, then the store (`la_setidx`,
   `la_setuse`). So `[xs[1], xs[0]] = xs` reads what it has just stored
   (`lb_selfset2`), and `[a, b] = [b, a]` swaps, as the array is made first
   (`la_swap`).
   - A target in brackets may be any expression. An unknown name is
     `unknownVariable`, and what is no place, such as a literal or a call,
     `immutablePlace`. Where no error may be raised, `raisingCall` comes first
     (`va_*`, `wa_*`). [expression-targets](../expression-targets/README.md)
     has the rule for every target.
   - `[a, b] += e` is `immutablePlace`, as a list literal is a new value
     (`lb_aug`). In a chain, `a = [b, c] = e`, the value of the pattern is what it
     took apart, so an array needs a copy that is not allowed (`wa_1`, `wa_2`,
     `wa_19` to `wa_24`).
   - `var a` and `ref a` where a value stands, as in `x = var a`, and
     `var (a, b)` with no value, are `invalidType` (`xa_*`, `wa_14` to `wa_16`).
   - `^` moves nothing here: after `[a, b] = xs^`, `xs` can still be used
     (`lb_afterxfer`, `zb_*`).
7. **In a `for`** the names are references that cannot be changed (`lf_set`), and
   `for var` copies. A name may stand for the value that a getter gives (`place3_*`).
   Where no error may be raised, the test of a length is `raisingCall`, but only once
   nothing else is wrong in the function (`ya_11`, `ya_12`, `place1_*`). An array whose length
   fits needs no test.
8. **Tuples in lists and lists in tuples** (`n_*`, `lb_*`, `random_*`). The names
   of the tuples of a declaration are declared first, in the order of the text,
   and then those of the lists in them; values die in the reverse order. When
   the value is a tuple of its own, the whole of it moves out first, element by
   element, and so does each tuple in it when its turn comes. An element then
   moves to its name; one that comes after a list pattern moves once more.
9. **An assignment to a tuple** of a value of its own, `(a, b) = (e, f)`, moves
   the whole tuple out and then each part into its place, so each part moves
   twice (`sa_*`).

`for [a, b] in xs` makes the pinned compiler crash: over a list of lists always,
and over arrays when it does not optimize. That is reported
(modular/modular#7958, with a fix under way), so no program here runs such a
loop. The deaths and copies of rule 7 were seen over arrays, optimized.

## Predictor

`random_*` are 30 of 205 random programs: declarations, assignments, `ref` and
others, with patterns of tuples and lists nested up to three deep. The model
prints what the compiler does for all 205.

## Probes

The values print when they are made, copied (a copy adds 100), moved (a move
adds 1000) and destroyed. `la_*` and `lb_*` are declarations and assignments,
`lf_*` loops, `ls_*` forms that are no pattern, `ea_*`, `fa_*` the
elements of a type whose getter prints, `jb_*`, `ma_*` numbers, ranges and vectors,
`va_*`, `wa_*` targets that are no name and chains, `xa_*` `var a` as a value, `ya_*`
changes through the view of `*b`, `zb_*` a value given with `^`, `n_*` a table of shapes (`T` a
tuple, `L` a list) by the kind of statement, and `sa_*` assignments to a tuple.

## Status

Steps 1 to 4 of the loop are done, and the model follows the rule. What it does
not do yet is in `behind.json`:

- the move of an array moves each of its elements, and in the model only the
  whole (`n_*`, #1593);
- a `for ref` over a list literal (`place1_c7`);
- `var p: P = [1, 2]` for a struct with an initializer that has `*a: Int` and
  `__list_literal__: NoneType` (`ol_nonetype`);
- a tuple of targets that gives its value to the target before it (`va_24`,
  `va_25`).
