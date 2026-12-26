# Feature: iterators over a text, and lists of its views

Part of the feature "text methods, views of a String, t-strings and
characters" (#1820), whose first page is
[string-methods](../string-methods/README.md). Loops over a text are in
[characters](../characters/README.md), views in
[string-spans](../string-spans/README.md). This folder covers what those two
leave open: an iterator as a value, `enumerate` and `zip` over views, and
lists of views, a comprehension's among them.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **Types.** `s.codepoints()` is a `CodepointsIter`, `codepoint_slices()` a
   `CodepointSliceIter`, `graphemes()` a `GraphemeSliceIter`, `bytes()` a
   `BytesIter` and `grapheme_indices()` a `GraphemeIndicesIter`, each with the
   origin of the text: that of `s`, or `ImmStaticOrigin` for a literal
   (`v_ty`, `v_ty2`, `v_ty4`). None of the names is in the prelude (`fn_1`). A literal has no
   `bytes` (`ln_lit`) and no `grapheme_indices` (`t_gi_lit`).
2. **An iterator is a value that shows the text.**
   - A copy goes on by itself: `var j = it`, `it.copy()`, and each loop,
     `List(it)`, `enumerate(it)` or `zip(it, ...)`, which leaves `it` where it
     was (`v_cp`, `v_copy*`, `a_rest`, `q_38`). `it^` moves it (`a_move*`).
   - It can be assigned another iterator of the same type over the same text,
     and nothing else: `typeMismatch` (`a_assign*`).
   - A list, a tuple, an `Optional` and a `ref` can hold one (`t_*_of`, `t_ref_*`), and
     `iter(it)` is a copy (`t_iteriter`).
   - It is a view for the rule of invalidation: after a change of the text any
     use of it is `invalidatedReference` (`v_change*`, `q_9`, `q_29`). It
     keeps what owns the text alive (`a_death`). The views it gives have the
     origin of the text too, also in an `Optional` or a tuple: they are invalid
     after a change (`t_kept_*`, `t_opt_mut`), and those of a literal are
     `StaticString`s (`t_litstatic`, `t_static`). Code points and bytes are
     values, which last (`t_kept_cp`, `t_kept_by`).
3. **What it can do.**
   - `len(it)` counts the parts that are left, for all but
     `grapheme_indices()`, which is `noMatchingInit` (`ln_*`, `a_gi3`).
   - `next(it)` and `it.__next__()` give the next part and raise
     `StopIteration` after the last one, so a function that cannot raise must
     not call them: `raisingCall` (`v_next*`, `a_nonraise*`). A method that
     moves the iterator on, called on one that no variable holds, is
     `immutablePlace` (`m_39` of [text-bytes](../text-bytes/README.md)).
   - Every iterator has `__next__`, `__iter__`, `copy`, `nth`, `count` and
     `bounds`; the other methods depend on the kind, and one that it lacks is
     `unknownAttribute` (`mb_*`). `next()` gives an `Optional`, empty after the
     last part: all but `bytes()` and `grapheme_indices()` have it.
     `peek_next()` gives the same and stays: `codepoints()` and
     `codepoint_slices()` have it. `next_back()` and `peek_back()` take the
     parts from the end: `codepoint_slices()` and `graphemes()` have them. The
     two `_reversed()` iterators have what the forward ones have (`v_peek*`,
     `v_nextback`, `a_while*`).
   - `nth(n)` gives the part with the number `n` as an `Optional`, empty when there
     is none, and `count()` the number of parts left. Both work on a copy, so the
     iterator stays (`t_nth_*`, `t_count_*`). A negative `n` stops the program,
     for every iterator of the library and also when no part is left (`t_neg`,
     `n_neg_*`).
   - `bounds()` is `(0, None)` whatever is left, but `(n, n)` for `bytes()`
     with `n` bytes left (`t_bounds_*`).
   - `next()`, `next_back()` and `peek_back()` need an iterator that a place
     holds, `immutablePlace` otherwise, and `peek_next()` does not (`t_*temp_*`).
   - **Backwards only in rounds.** What a `_reversed()` iterator gives from the
     end is what `next(it)`, `nth`, a loop, `List` and `enumerate` ask for.
     `it.next()` and `it.peek_next()` take the first part that is left, and
     `it.next_back()` and `it.peek_back()` the last one, as for the
     forward iterators: `next(it)` and `it.next()` of `"abcde"` give `e` and `a`
     (`t_ends_csr`, `t_ends_grr`, `r_*`).
   - `grapheme_indices()` gives tuples of the byte where a cluster starts and
     the cluster (`t_gi_*`).
   - It has no truth value (`noMatchingInit` for `Bool`, `bl_cp`), no
     subscript (`notAList`, `a_sub`), no `in` and no `==` (`missingMethod`,
     `in_1`, `a_eq`), and it cannot be printed (`notPrintable`, `pr_cp`).
   - `reversed`, `max`, `any` and `Set(...)` of it are `noMatchingInit`
     (`ln_rev`, `rv_*`, `mx_1`, `a_minmax`, `a_set`). So are `iter(s)`,
     `enumerate(s)` and `zip(s, s)` of the text itself (`a_iterstr`,
     `a_enum_str`, `a_zip_str`), and `map` with a function that takes a
     `StringSpan` or a `String` (`mp_1`, `a_map2`).
4. **`enumerate` and `zip` over views** go over every iterator above and over
   a list of views such as `s.split()` (`en_*`, `zp_*`, `q_36`, `q_47`,
   `q_68`).
   - A start of the count is a keyword, `enumerate(l, start=1)`; by position
     it is `noMatchingInit` (`q_48`, `q_49`).
   - `zip` ends with the shortest (`q_38`, `q_62`).
   - The names of a plain loop cannot change: `immutablePlace` (`q_35`,
     `q_59`, `q_60`, `q_64`, `q_66`). Those of `for var` can, which copies the
     element of a list (`q_67`).
   - A number of names that is not that of the parts is `invalidType` (`q_40`,
     `q_41`).
   - The loop reads the text at the head of each round, so a change of it in
     the body is `invalidatedReference` (`a_enum_mut`, `q_34`, `q_43`).
   - `zip` has a version that reads its arguments and one that owns them, and the
     cheaper one runs. A list literal costs one to read and nothing to own. An
     iterator that a variable holds costs nothing to read and two to own. One that
     can be copied implicitly, as those of a list, a range or a text can, is only read,
     and one that owns elements is only owned: together they are `noMatchingInit`
     (`z_iterowned`, `z_rangeowned`). So `zip(e, [1])` reads `e`, an `enumerate`,
     `zip(e, [1], [2])` is `ambiguousCall`, and with three literals the owning
     version runs and `e` is `implicitCopy` (`z_enumlit*`, `z_namelit`,
     `z_iterlit`, `z_textlit`).
5. **`List(it)`** is a list of what the iterator still gives: views for
   `codepoint_slices()` and `graphemes()`, `Codepoint` or `UInt8` for the
   others (`li_*`, `a_rest2`). `List[T](it)` works where `T` is that type
   (`li_t*`).
6. **A comprehension over views gives a list of views**, when its element is a
   view: `[c for c in s.codepoint_slices()]`, `[w.strip() for w in s.split()
   if w]`, `[s[byte=i] for i in range(3)]` (`co_*`, `a_l_*`, `q_6` to `q_8`).
   Several `for` clauses work (`a_l_two*`, `q_16`).
   - The views have the origin of what they show: of the text that the
     iterable cuts, whatever the views in between, or of the list whose
     elements are cut, as in `[w.strip() for w in words]` (`q_5`, `q_6`,
     `q_18`).
7. **A list of views is an ordinary list** whose elements have that origin.
   - A view of another text does not fit in: `typeMismatch` (`q_22`). A
     literal that lists views of two texts joins the origins (`a_l_lit2`).
   - `view in l` works, a `String` or a literal on the left is
     `typeMismatch` (`a_l_in`, `q_1` to `q_4`).
   - What else it does is rule 10 of [text-views](../text-views/README.md).
   - It is no `List[String]`: `typeMismatch`, also as the annotated type of a
     comprehension (`a_l_ty3`), and a parameter `List[StringSpan]` takes none
     (`a_l_f`). `sort` of it is `noMatchingInit` (`a_l_sort`).
   - A change of the text makes the list invalid (`co_9`, `a_l_other2`,
     `q_11`). With `words` a list of texts, `words.append(...)` does, and an
     assignment to one element does not (`q_5` to `q_7`).
   - A negative index is `negativeIndex`, as for every list (`a_sub2`).
   - It keeps what owns the text alive (`a_l_death`).

## How it was checked

The probes came in three rounds, and the rule was read from them. A fourth
one, `t_*`, `r_*`, `z_*` and `n_*` in `taking_*.cases.json`, asked each kind of
iterator the same questions when the model got iterators over a text as values.
It corrected one guess, that `next()` of a backwards iterator goes
backwards as well. The model
follows the rule: where it gives an answer, the answer is the recorded one, except on
the programs that `behind.json` lists, nearly all of which make a set or a
dictionary of views.
