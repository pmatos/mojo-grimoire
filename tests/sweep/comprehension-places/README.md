# Feature: a comprehension given to a place

A part of the comprehensions (#1826)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). What a
comprehension is, and the type it has, is in
[comprehensions](../comprehensions/README.md).

## Rule

1. **A comprehension fills the place it is given to.** `p = [e for x in xs]`
   makes no list of its own that then moves into `p`. It is

   ```mojo
   p = List[T]()
   for x in xs:
       p.append(e)
   ```

   and so is `var p = …` or `ref p = …` with a new `p`, also with a type, in
   parentheses, and for each name of `var p, q = …` (`uc_decl_*`, `uc_typ`,
   `uc_par`, `ud_par_t*`). `p` may be a variable, a field, an element, a part of
   an `Optional` or of a tuple, or what a function returns by reference (`uc_fld*`,
   `ud_el*`, `uf_opt`, `uf_tuple`, `uf_arr`, `uq_rget`). A set fills with
   `add` and a dictionary with `__setitem__` (`ud_set`, `ud_dic*`).
2. **So the old value goes first.** The indices of `p` run once, then the old
   value of `p` is destroyed, and then the first iterable is evaluated
   (`uq_idx*`, `uc_old*`, `ud_old*`, `uq_len2`).
   - The comprehension reads `p` as filled so far: `ys = [len(ys) for …]` gives
     `[0, 1, 2]`, and `if i not in ys` drops what is there already (`uq_len`,
     `uf_wh`, `uf_rec`). A `p` with no value yet may be read too (`uq_ctr_un*`).
   - **`xs = [x + 1 for x in xs]` leaves `xs` empty**, and `ys = [… for y in ys]`
     with a filter, over `xs.copy()`, for a set, a dictionary, a field and a `ref` too
     (`uq_ctr*`). A draft report calls this a bug of the compiler:
     `docs/conformance/compiler-bugs/issue-1826-comprehension-own-list.json`.
   - A view of `p` or a reference into it that the comprehension uses is
     `invalidatedReference` (`uq_ctr_v`, `uf_refi`), and `xs^` in it is
     `uninitializedUse` (`uq_ctr_mv*`).
3. **A raise leaves what the rounds before it made** (`uq_rz*`, `uf_try2`).
4. **Deaths.** A variable that the comprehension is the last to use dies after
   the loop. When nothing reads `p` afterwards, `p` dies at once, before that
   variable (`uc_decl_*`, `uc_two*`, `ud_src`).
5. **A `p` that cannot change** is `immutablePlace` before any error in the
   comprehension (`uq_ro*`).
6. **Everywhere else the list is a hidden variable**, finished before it is used: an
   argument, an operand, a part of a literal, `return`, `_ =`, `:=`, `+=`, an arm of
   a conditional (`uc_arg*`, `uc_ret*`, `uc_und`, `uc_lst*`, `uc_cond`, `ud_plus`,
   `ud_walk`). A place that a setter writes takes the finished value, as in
   `d[k] = [e for …]` (`uq_dic*`, `uq_set`), so there and in `xs = [… for x in xs] + [7]` the old value
   is still whole.

## Probes

`places` holds the places and the other positions (`uc_`), `order` what dies when
(`ud_`), `partly` raises and comprehensions that read their own place (`uq_`), and
`statements` more kinds of places and statements (`uf_`).

## Left

`uf_gsf` assigns to an element of what a getter returns, where a setter exists too:
another error comes first (#1740).
