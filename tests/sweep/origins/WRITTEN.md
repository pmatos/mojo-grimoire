# Origins that a program writes

These rules go on from those in [README.md](README.md), which says how they were found and tested.

18. **What may be written as an origin** (`wr_*`). Where a type or a signature expects one, a type, a
   literal, a function or `None` is `typeMismatch`, a name that nothing has `unknownVariable`, and a
   variable that is no origin `valueAsType`. In `origin_of(…)` a type, a literal and a function are
   `escapingReference`. The error is the same in a signature, in the type of a variable and in a call.
19. **An index in an origin** (`ix_*`, `oi_*`, `ir_*`, `im_*`, `iv_*`, `is_*`, `ip_*`), `origin_of(xs[i + 1])`. The index never
   runs, and the origin is that of every element, as for a number. It is checked as an expression is in that place, with
   its own error (`ir_adt`, `is_twob`). A call that may raise needs no `raises` (`ir_ra`), and `(1, 2)[5]` is no error
   (`ir_t5`). A parameter `ref xs` has no `xs.pop()` (`ir_mpop`), but a `mut` one and a variable do (`im_mpop`, `iv_mpop`).
   Its value must have a type that an index may have, a number of any type (`oi_r_div`, `oi_r_conv`) or a list or a set of
   numbers (`ir_l2`, `is_set`), and any other is `noMatchingMethod` (`oi_r_cmp`, `oi_r_fns`).
   A slice has no origin there: `escapingReference` (`oi_r_slice`). `len`, `Int`, `Bool` and `String` ask for the trait and
   not for the method (`is_len`, `is_int`).
   For a dictionary the index is a key, and for a struct what its `__getitem__` takes. A value of another type, even
   of another type of integers, is `typeMismatch` (`ws_di_i8`), and no key has to be there (`ws_d_missing`). The
   origin is that of the reference that the method returns, `d["value"]`. A method that returns a value and a subscript
   of a number are `escapingReference` (`ws_g_val`, `ws_q_num`), and a type without the method is `notAList` (`ws_q_set`).
   Several arguments, some by name, bind as in a call and pick one of several methods (`ip_kwji`, `ip_m_t`).
   Each element of a tuple is a place of its own (`ip_t0`). Its index must be known before the run: operators,
   conditions and `Int` on literals are computed (`ip_te`, `ip_tcond`), a variable is `valueAsType` (`ip_tv`), a call that
   may raise `raisingCall` (`ip_tints`). The result of another function is not computed, so `t[min(1, 2)]` is no
   `t[1]` (`ip_tmin`). A part of a text is `escapingReference` with `byte=` or `codepoint=` (`ip_ss`).
20. **Methods called on a struct with origins** (`st_*`, `sm_*`). In `V[origin_of(a)].make(p)` the
   origin is `Self.o` in the types of the parameters and of the result, so a pointer to `b` is
   `typeMismatch` (`st_makeb`, `st_ofb`), and `V[origin_of(a, b)].make(Pointer(to=a))` has the type
   `V[origin_of(a, b)]` (`st_makeab`). `V.make(p)` and `V[_].make(p)` find the origin from `p`.
   `V.two()`, whose parameters say nothing of it, is `arityMismatch`, inside `V` too (`st_two0`, `sm_own2`), but
   `Self.two()`, and `v.two()` on a value, give their own (`sm_self2`, `sm_val2`).
21. **A reference from a subscript that is looked up late** (`lg_*`). In `f(d[k], g(d))`, `d[k] += g(d)` and
   `print(d[k], g(d))` the lookup `d[k]` runs after `g`, when `d` is a dictionary or a struct with a setter (rule 4 of
   `../dict/README.md`). So what `g` changes ends no reference that `d[k]` gives. A struct with no setter runs
   its getter first, and then the same call is `invalidatedReference` (`lg_n_*`). So is `f(Pointer(to=d[k]), g(d))`.
22. **Views with a written origin** (`wo_*`). `Span[T, origin_of(x)]` names exactly the place `x`. The origin
   of `Span(a)` is `a` for an array and `a["element"]` for a list, and that of a view of a text `a["bytes"]`. So
   `var v: Span[Int, origin_of(a)] = Span(a)` is valid for an array, and for a list or a text no view fits
   the type. The errors are those of rule 4, and `Span[Int, origin_of(a)](a)` is `noMatchingInit`. The
   same holds for a field, `origin_of(b.x)`, and in a parameter, a result, a list and a struct.
23. **A parameter whose type names another parameter** (`wo_q_*`). In `def g(l: List[Int], p: Pointer[Int, origin_of(l[0])])`
   only a `ref l` stands for the caller's variable. The origin of a `read` or `mut` parameter is its own, which no
   pointer of the caller has, so each call is `typeMismatch`, also `g(a, Pointer(to=a[0]))`. The same holds for
   `self`. For `ref l` the pointer must have the origin of the argument, and one that may change it is
   `argumentExclusivity` (`wo_q_ref_mut`), so only `ImmPointer` and `ImmSpan` are of use there.
24. **An origin as a value** (`ov_*`, `values`). `ImmAnyOrigin` and the other origins that the prelude names are values. A variable, a list,
   a tuple or an argument holds one, it copies implicitly, and `x^` leaves it in place. Nothing reads it: `print` is `notPrintable`,
   `==` and a call are `missingMethod`, a member is `unknownAttribute`, and it is no `Int`. A variable `o` that holds
   one is no origin: `Pointer[Int, o]` is `valueAsType`.
