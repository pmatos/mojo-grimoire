# Feature: pattern matching

A feature of the rule loop (#1810)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers `match` and the other statements that take a pattern, and the
types with cases, `enum` and `union`. This folder holds what a match does,
the points 4 to 8 below, with the probes of all but point 7, which are in
[match-owned](../match-owned/README.md).
[match-patterns](../match-patterns/README.md) holds the statements, the
patterns and coverage, the points 1 to 3, and [enums](../enums/README.md)
the declarations, point 9. The feature
combines with settled rules: copies and moves
([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592), raising
([raising](../raising/README.md), #1593) and the parts of tuples and
optionals ([tuples](../tuples/README.md), #1332).

## Rule

This rule explains the recorded result of every probe in the four folders
(steps 1 to 3 of the loop). The hypothesis was that a `match` is a chain of
`if` statements, that a name is a `ref` to a part of the subject, and that
`var a` is `var a = part`. The probes kept that with two changes: cases
that test the same part share the test, and a pattern can take a value
apart, which moves what `var a = part` would copy.

4. **Order.** The subject is evaluated once (`z_tuple_effects`,
   `ub_order_args`). Then the first case that matches runs, and no other. A
   case tests its parts from left to right, a struct's in the order the
   pattern names them (`mc_test_order`, `sq_field_order`), and stops at the
   first that fails. A value after `==` is made when its test is reached, and
   dies right after it (`z_eq_not_evaluated`, `trace_eq`). `.c` asks only
   which case the value has, and calls no `__eq__` (`z_enum_field_eq`). When
   every test has passed, the names are bound, in the order of the text
   (`mc_bind_after_test`), then the `if` runs, and then the body. If the `if`
   gives false, what was bound dies, and the next case is tried. So with
   `p | q if c`, when `p` matches and `c` is false, `q` is not tried
   (`z_or_guard_retry*`). When no case matches, nothing runs.
5. **Shared tests.** A case is the list of its tests: "this part has this
   case" and "this part equals this literal". Neighbouring cases whose next
   test looks at the same part are decided together, with one answer for all
   of them:
   - when the part has the case, or equals the literal, those that ask for
     another one are passed over, and
   - when it does not, so are those that ask for the same.

   Then the same is done with the tests that are left to them. A case with
   no test left, or whose next test looks at another part, ends the group,
   and what was known is forgotten after it. A test by `|`, by a list or
   under `as` is never shared. `== 1` counts as the literal `1`, and no other
   test by `==` is shared, such as `== (1 + 1)` or `== E.a`.

   This changes no answer. It decides which code can follow a test, and so
   when a variable that a later case uses dies (point 8). After
   `case 1 if c`, `case 1` can follow a false `c` and `case 2` cannot
   (`rb_*`). After `(1, _)`, `(1, 2)` never runs, and after `(_, 2)` the
   compiler takes `(1, 2)` for a case that may run (`re_t2`, `re_t3`). Two
   statements never share, nested or one after the other (`sm_*`).
   `ra_*`, `rc_*` and `re_*` are the other combinations.
6. **What a name is.**
   - `a` is a reference to its part of the subject that can only be read,
     and `ref a` one that can change the part when the subject can be
     changed there. The subject may be any place, such as a parameter, an
     element or a call that returns a reference (`sb_*`). Of a new value or
     of `x^`, `ref` can only be read too (`rs_ref_own_set`, `rs_ref_immut`).
     Changing a name is `immutablePlace` (`rs_int_name_set`,
     `rs_name_pass_mut`), and `^` cannot take it away
     (`transferFromElement`, `rs_name_xfer*`). Given to an owner it is
     copied, at its last use too (`rs_name_take*`).
   - A name **sees later changes** of its part (`rs_reassign_whole`,
     `rs_reassign_field`, `rs_mutate_int`). After a change of a list, an
     `Optional` or a union, a name of what it held is `invalidatedReference`
     (`rs_reassign_use`, `rs_mutate_opt`, `rs_mutate_list`,
     `us_int_name_after_change`), and after the subject was moved,
     `uninitializedUse` (`rs_move_subject`).
   - Two `ref` to parts of one tuple or struct can be given to one call.
     Two to the same part, or to the values of one union's case, cannot:
     `argumentExclusivity` (`rs_ref_alias*`).
   - `var a` is a variable of its own. It copies its part, as `var a = part`
     does, or takes it, by point 7. A copy that is not allowed is
     `implicitCopy`, where the name stands.
   - `p as a` binds as a bare name does.
7. **Taking a value apart.** The subject is **owned** when it is a new
   value or `x^`. A case takes an owned value apart, so that each `var`
   gets its part by a move and needs no copy, when all of these hold
   (`mc_own*`, and `cs_*`, `n_*`, `v_*`, `w_*`, `u_*` in
   [match-owned](../match-owned/README.md)):
   - the case has no `if` (`mc_own_guard_var`, `cs_guard_const`),
   - it has a `var`, and no name of another kind: no bare name, `ref` or
     `as`, even of an `Int` (`cs_int_name`, `cs_as_inner_var`), and no `|`
     that binds (`cs_or_same`; `cs_or_inner` has one that does not),
   - no part of it that holds a `var` is a list, a type with its own
     `__deinit__`, or a pattern other than `var a` straight inside `.some`
     (`mc_list_varM`, `ub_deinit_*`, `n_op*`).

   If one fails, each `var` of the case copies. Other cases of the same
   `match` do not matter (`cs_earlier_name`, `cs_or_other_case`), nor do
   tests (`cs_eq_test`).

   The parts move like this:
   - `var a` for the whole value takes it, with no move (`w_*_tmp_var`,
     `w_*_move_var`).
   - **A tuple or a union's case**: each part is moved out, in order, `_`
     included. Then each is handled in order: what `_` or a test stands for
     is moved once more and dies, and what a pattern with a `var` stands for
     is taken apart in turn (`v_tu_*`, `v_un_*`, `uu_un_tmp*`).
   - **A struct**: the fields that no `var` needs die at once, also when
     the struct is a part of a tuple that has only just been moved out. Then
     the others are moved, in the order of the pattern (`v_st_*`, `vn_*`,
     `uu_st_tmp`).
   - **An `Optional`**: its value is moved once (`vn_opt*`).

   A variable given as `x^` has no value after a case that took it apart
   (`mvb_*`). After any other case, a failed one included, it still has it:
   `match x^` alone does not end `x` (`z_xfer_*`, `mvb_second_wild`), as
   `_ = x^` does not.
   A field given as `p.t^` stays where it is: `var a` is the field by another name,
   and `a^` moves the field out of `p` (`na_*`, `mb_*` in the other folder).
8. **Lifetimes.** All follows from the destruction rule, with these uses of
   the subject:
   - Each test of the subject is a use of it, and so is each use of a name
     for a part (`od_*`). A value whose last use is a test dies right after
     it, before the choice; one that some later case needs and another does
     not dies on the way into the other (`od_1` to `od_11`).
   - **Binding** is a use when the pattern names an element of a tuple, a
     value of a union or of an `Optional`, or has a `var`, even if the name
     is never used. A name for the whole subject, or for a field reached by
     fields only, is not (`ub_*`, `up_*`, `uc_*`, `pk_*`). So a variable that
     was moved away can be the subject of `case _`, `case k` and
     `case P(t=k)` when `k` is not used, else it is `uninitializedUse`
     (`us_moved_*`, `us_uninit_*`). A subject written `x^` is always a use.
   - When a `match` that owns its subject ends with a `var a` for the whole
     and `a` is not used, that is no use either (`ub_var`).
   - A subject and names that die together die in the reverse order of
     their creation, the names first (`us_del_order_*`, `w_*`, `u_*`).
   - A case that can never run, as point 5 or coverage tells, uses nothing
     (`ra_*`). It never runs either when the cases before it, without an `if`,
     cover each combination that it may match. Its tests are still made when
     it only repeats a literal.
   - **The order of errors.** The subject comes first. Then the patterns and
     conditions of all cases are checked, in the order of the text, and only
     then the bodies, those of cases that never run included (`z_two_err_*`).
     Uses without a value and missing returns come after all of these.
9. **A type as the subject**, `match T:`, `match Int:`, `match List[Int]:` or
   `match type_of(x):`, is decided when the program is built (`ta_*`). The cases ask
   `== U`, or match everything with `_`. They are a chain of `comptime if`, so all are
   checked and one is built, but the `if` of a case runs in the program. A name for
   a type, a type with no `==` and `if case` are errors. The first case that is no
   `_` says which (`type_*`): a literal has the error of `T == 3`, a name is
   `typeAsValue`, `ref x` an `escapingReference`, and a tuple or a struct
   pattern `invalidPattern`. A `guard` looks at the type first.
10. **Lines.** Each `case` may stand less deep than the one before it, down to the
   column of the `match`, and none deeper (`ln_shallower_case`, `syntax/ln_*`). The body of a
   case is a block as any other, deeper than its `case`. No other statement may do this:
   not an `else`, an `except`, a case of an `enum` or a member of a struct.

## Left out

Programs that meet a likely compiler bug are not recorded. Each has a
record, and those with a draft report are listed on #177:

- Literals that one value equals, though they are spelled differently
  ([record](../../../docs/conformance/compiler-bugs/issue-1810-literal-order.json)).
  The compiler tests the literals of a group by the order of their spelling,
  so a later case can run. In what order and how often a type's own `__eq__`
  is called for literals is left open until Modular answers, and the model takes
  the order of the text. The probes that print from `__eq__` use `==`, which is
  never shared, or literals in order. A negative literal is tested in its place
  too, and shared with no other case (`ha_*`).
- A use of `x` after `match x^` whose case `var a` does not give `a` away,
  and `case var a as b` of an owned subject: the two are one value
  ([record](../../../docs/conformance/compiler-bugs/issue-1810-moved-subject.json)).
- `.some(var a) as w` on an owned `Optional`
  ([record](../../../docs/conformance/compiler-bugs/issue-1810-optional-as.json)).
- A case that earlier ones cover, but not by point 5, before one that they
  do not cover
  ([record](../../../docs/conformance/compiler-bugs/issue-1810-covered-case.json)):
  the program traps. A newer nightly fixes this.
- A list pattern in a `for`, which crashes the compiler at `-O0`:
  `modular/modular#7958`. A list pattern with a `*` in a `guard case` crashes
  it at both levels: `modular/modular#7960`.

## Tested by prediction

A generator wrote random functions that match values of up to two layers
of tuples, structs, `Optional` and unions, new, held in a variable or given
as `x^`. They use every kind of pattern but lists, and have conditions,
assignments and matches inside matches. The types print their copies, moves
and deaths. A predictor applied the points 4 to 8 and the settled rules to
give every printed line, or the rejection of a copy or of a use without a
value. It leaves out covered cases and the bugs above.

Its misses taught point 5, that a test is a use of its own, which bindings
are uses, and when a struct's unneeded fields die. After the last change,
800 new functions out of 800 agreed. `r_*` are 100 more, written after that
and recorded here.

Point 5 was also tested by itself, with a type whose `__eq__` prints: 800
random functions out of 800 called it as predicted, once the predictor
sorted the literals of a group by spelling. They are not recorded, as that
order is left out above.

The points 1 to 3 and 9 were tested by hand-written probes and by tables of
combinations only.

## Probes

Most probes share their declarations: `NAME.cases.json` lists the body of
`main` of each, or the whole program after the shared types, and
`NAME.template` the rest. `T` prints when it is copied (a copy adds 100 to
its number) and destroyed, `V` also when it is moved (a move adds 1000), `M`
can only be moved, `X` is copied only by `.copy()`, and `Q` prints its `==`.
`P`, `PV` and `PM` are structs with two fields of these, and `U`, `UV` and
`UM` unions with `one(T)`, `two(T, T)` and `nil()`.

- `trace_*`, `mc_*`: matching, owned subjects, conditions.
- `ln_*`: cases, guards and their `else` on lines of their own. The layouts that
  are rejected while parsing are in `tests/parse/pattern.cases.json`.
- `mix_*`: a match beside a `with`, a dictionary, a pointer, a getter, a
  comprehension, a C function, a vector, a file or a path, a set, a default
  value, a chained comparison, a loop with an `else`, code of compile time, or an
  error that passes them.
- `rs_*`: changes and moves of the subject, and references; `sb_*`: other
  subjects, and names; `ub_*`: unions as values, and what binding uses;
  `us_*`, `up_*`, `uc_*`, `pk_*`, `od_*`: uses and the order of deaths.
- `ta_*`: types as the subject. `ha_*`, `fb_*`, `ia_*`, `li_*`: literals and a type
  that prints its `==`.
- `ra_*`, `rb_*`, `rc_*`, `rd_*`, `re_*`, `sm_*`: shared tests.
- `z_*`: values after `==`, generic functions, loops, two errors.
- `r_*`: the random functions.

### Which error comes first

The tests are checked in the order in which they run, not in that of the text. Cases that test one
number are chosen from together, so a test of the wrong type comes before the body of a case above it
(`order1_*`, `order2_*`). The literals of a text are compared one by one, each before the guard and
the body of its case (`order3_*`, `order7_*`). The names of the alternatives of a pattern are compared once
their tests are checked (`z_two_err_or`, `order4_*`), and a case that nothing reaches is checked last. A plain name in an alternative for a value that is
made anew is an `invalidPattern` (`da_orwhole`, `order5_*`).

## Status

Steps 1 to 4 of the loop are done. The rule explains each result of the four
folders, about 1,900 probes recorded at both of the suite's compiler settings. The
model follows it ([decisions](../../../docs/decisions/semantics-pattern-matching.md))
and agrees with all but those in the folders' `behind.json`. Each of these waits for
another feature, whose issue the list names. [list-targets](../list-targets/README.md),
[generic-cases](../generic-cases/README.md) and
[comptime-match](../comptime-match/README.md) have more programs, and
their own lists.

- A literal that is compared by a program's own `__eq__` with a parameter of a
  literal's type (`trace_lit_eq`, `li_user_lit`, `li_7`, #1917).
- Which of two errors comes first when one is an unknown decorator (`sa_1`, `sa_2`, `sa_15`, #1819).
- `var a` in each alternative of a pattern for a sequence of the program's own (`order4_c1`, `order5_*`, #1594).
- An `enum` declared in a function or a struct (`en_in_fn`, `en_in_struct`, #1600).
- A list pattern for a type (`type_list_pattern`, #1596).
- The order of literals, a likely bug of the compiler (`int_wrap`, #177), and a name of a part
  returned or set as a reference (`rs_ret_ref`, `db_refsetor`, #1822).
- A field that nothing reads again before it is assigned in a case dies before the
  case starts, as in the body of an `if` (`rs_reassign_field_other`, #1593). The
  model keeps it up to the assignment, in the body of a `while` too.

The random programs of the predictors were also run by the model: 12,000
that match values and 16,000 that call `__eq__`. It printed what the
predictor said for all but one and those that meet a bug above.
