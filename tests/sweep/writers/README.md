# Feature: writers and what they are given

A feature of the rule loop (#2056)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
`write_to` or `write_repr_to` that a struct declares, the writer `w` in its
body, and structs that are writers themselves, `struct Buf(Writer)`. How often
a value is written, and what is written of a struct with no `write_to`, is in
[writing](../writing/README.md).

In one sentence: to write a value is to call `write_string` of the writer once
for each piece of the text, in order, and `w` in a body is a value of some type
of which only `Writer` is known.

## Rule

### A writer

1. **`Writer` asks for `write_string(mut self, string: StringSpan)`** and gives
   `write(*args)`. `read self` fits too (`ow_read_self`). One that is missing,
   raises, or takes a `String` is `traitConformance` (`ow_missing`,
   `ow_raises`, `ow_wrong_sig`, `ow_string_write`). A struct may declare its
   own `write`, which then stands for the default, also where a value writes
   itself (`ow_own_write`).
2. **Every value that can be printed has `write_to(w)` and
   `write_repr_to(w)`**, numbers and literals included (`ow_int_write_to`,
   `ow_list_write_to`, `ow_repr_direct`, `ow_repr_all`). `w.write(x)` writes
   what `print(x)` prints, and `write_repr_to` what `repr(x)` gives. The one
   parameter is `writer` (`wb_4`, `we_*`). No argument, two, or one of another
   name is `arityMismatch`, a keyword beside a writer `unexpectedKeyword`, and a
   place that is no writer `typeMismatch` (`wb_9`, `wb_10`, `wc_2` to `wc_16`,
   `wd_6` to `wd_9`). Only then does it count that a list or an `Optional` holds
   what cannot be written, `violatedConstraint` (`wb_8`, `wc_17` to `wc_20`).
   A writer with no value is `uninitializedUse` (`wv_*`, `wc_22`).
3. **`print(file=w)` takes no writer of the program** (`ow_print_file`:
   `typeMismatch`).

### The pieces

4. **A text is one piece**, and so are a truth value and `None` (`ch_strings`,
   `ch_bool`). A character of its own is one too (`ch_codepoint`).
5. **An integer** is `-` if it is below zero, an empty piece, and its digits;
   zero is no exception (`ch_int`, `ch_long`).
6. **A floating-point number** is `-` if it is below zero, and then, with an
   empty piece before each digit `d` that is not a padding zero (`ch_float`,
   `ch_float2`):
   - `nan`, `inf`, `-inf` and `0.0` are one piece;
   - with an exponent: the first digit, `.` and the other digits if there are
     any, `e+` or `e-`, a `0` if a negative exponent has one digit, and the
     digits of the exponent;
   - a whole number: its digits up to the last that is not zero, a `0` for each
     zero after it, and `.0`;
   - from 1 up: the digits, `.`, the digits;
   - below 1: `0` and `.`, or `0.` and a `0` for each zero that follows, and
     then the digits.
7. **A collection writes its signs and its elements one after the other**
   (`ch_list`, `ch_arr`, `ch_dict`, `ch_set`, `ch_opt`):
   - a list or an array `[`, the elements with `, ` between them, `]`;
   - a dictionary `{`, and for each entry the key, `: ` and the value, with
     `, ` between the entries, `}`; a set likewise;
   - a tuple `(`, an empty piece, the elements with `, ` between them, an empty
     piece, `,` if there is one element, `)` (`ch_tup`);
   - an `Optional` its value or `None`.
8. **A struct with no `write_to` of its own** writes its name, `(`, and for
   each field its name, `=` and its value, with `, ` between the fields, then
   `)` (`ch_default`, `ch_generic_name`).
9. **`repr`** writes a number as `Int`, `(`, its pieces, `)`; a text as `'`, a
   piece for each character, escaped where needed, and `'`; and a collection as
   the name of its type, whose parts are pieces too, `(`, the text of point 7
   with each element's `repr`, `)` (`ch_repr`, `ch_repr2`, `ch_nested_name`).

### `w` in a body

10. **`mut w: Some[Writer]` and `[W: Writer](…, mut w: W)` are the same**
    (`ow_generic`, `ow_some`). In the body `w` has `write` and `write_string`
    and nothing else. So `len(w)` is `noMatchingInit`; `w += s`, `if w` and
    `w == w` are `missingMethod`; `print(w)` is `notPrintable`; a copy is
    `implicitCopy`; an attribute is `unknownAttribute`, `w[0]` is `notAList`,
    `w^` is `notMovable`, and passing it to a `String` or to `Buf` is
    `typeMismatch` (`ub_*`, `eo_w_*`, `eo_len_w`, `eo_set_w`).
    `write_string` takes one text (`ub_write_string_int`).
11. **A function takes a writer as it takes any `mut` argument**: a place that
    may change, whose type conforms to `Writer`. A local reference to `w`, a
    helper, a method, a static method and another generic function all do
    (`ub_ref`, `ub_helper*`, `ub_method_helper`, `wt_static`,
    `xc_method_generic_writer`, `xc_generic_writer_twice`); so do an element of
    a list, a field, a struct that holds a writer, and one that inherits
    `Writer` through a trait of its own (`xa_list_of_writers*`,
    `xa_field_writer`, `wt_struct_field_writer`, `wt_trait_inherit`). A `read`
    writer is `immutablePlace` (`xa_read_writer`, `ex_read_param_to`), and
    `s.write` of a `read` String `noMatchingMethod`, since that method has two
    overloads (`ex_read_param`).
12. **A temporary is no writer**, neither in `x.write_to(Buf())` nor as the
    receiver of `Buf().write(x)`: `immutablePlace` (`xa_temp_writer*`,
    `wt_temp`), and `noMatchingMethod` for a `String`, whose `write` has two
    overloads (`ex_temp_string_write`). A reference that a method returns is
    one (`ex_ref_result_writer`).
13. **What is written may be no part of the writer**: `s.write(s)`,
    `b.write(b.n)`, `s.write(s[byte=0:1])`, `l[0].write(l[1])` are
    `argumentExclusivity` (`wt_self_*`, `xa_self_alias`, `ex_field_*`,
    `ex_other`, `ex_view`). `b.n.write_to(b)` is accepted, since `n` is passed
    by value (`ex_field_int_to`), and so is a tuple, which copies the text
    (`ex_tuple`).
14. **A variable of type `Some[Writer]`** is never destroyed, and so
    `missingExplicitDestruction` (`wt_var`).
15. **Between `mut w: String` and `mut w: Some[Writer]`** a call with a
    `String` takes the first (`wt_overload_writer`).

### Which `write_to` counts

16. A call that returns a reference to a writer is a place to write to (`tw_ref*`).
17. A `write_to` stands for the default of `Writable` when it takes one more
    argument by position, a writer of any type, may not raise and gives
    nothing. The names are free (`eo_selfname`). One with the writer by keyword
    alone does not fit, and the default is used beside it (`eo_kwonly`). Two that fit are `duplicate` (`eo_two_write_to*`). What
    happens beside one that does not fit is in
    [writing](../writing/README.md).
18. **The body is checked once, where it stands**, used or not
    (`eo_body_err`, `eo_body_unknown`, `eo_body_ret`, `eo_raising_call`).
    `print(a, b)` checks the types of all its arguments before it writes any
    (`eo_print_two`, `eo_print_moved`, `eo_print_uninit`).

### T-strings given to a writer

19. **A t-string writes a text before each hole and after the last one**, also an empty one: `w.write(t"{1}")` calls
    `write_string` with an empty text, `1` and an empty text (`template_empty`, `template_adjacent`). So does a
    t-string in a hole, and a variable that holds one (`template_nested`, `template_nested_variable`).

## Where the model is behind

A `write_to` may use a constant of its own type, `comptime RED = Color(0)`. When `print` needs that
`write_to`, the model takes the constant for one that needs itself (`co_constant_equal`, `co_constant_writer`,
`co_constant_self`, `co_constant_method`, #2501).

## Left out

- `ArcPointer`, references held by a writer and loops over characters are the
  topics of other features; the probes that use them (`wt_arc`,
  `wt_shared_count`, `wt_ref_writer`, `wt_indent`) say how writers behave with
  them.
