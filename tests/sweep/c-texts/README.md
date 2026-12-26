# Feature: texts for C

A feature of the rule loop (#2086)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
type `CStringSpan`, a text that C functions can read, as a value of a program.
The folder [c-library](../c-library/README.md) has the C functions that take
one, and [c-calls](../c-calls/README.md) how a program calls them. It combines
with settled rules: references into a value and what ends them
([origins](../origins/README.md)), and texts
([string-methods](../string-methods/README.md)).

A text for C is a pointer to bytes, the last of which is zero. That zero byte
is the only one: the text ends at the first.

## Rule

1. **How to get one.**
   - `s.as_c_string_span()` on a string literal, on a `StaticString`, and on
     a `String` that may change, whose bytes get a zero byte after them. A
     part of a text, a `StringSpan`, has no such method: `typeMismatch`
     (`span_c`, `span_*`). A value that no variable holds may not change:
     `immutablePlace` (`temp_owner`).
   - `CStringSpan(unsafe_from_ptr=p)`, where `p` is a `Pointer[c_char]`.
     Anything else is `noMatchingInit`: a pointer to `UInt8` or `Int8`, an
     address as an `Int`, an argument without its name, or none (`from_*`,
     `cstr_default`).
   - As the result of a C function, also as `Optional[CStringSpan[…]]`, which
     is `None` for the address 0 (`result_*`).
   - A literal does not convert to it: `typeMismatch`
     (`cstr_literal_ctor`).
   - The type must be imported from `std.ffi`, or it is `unknownVariable`
     (`nospan`). The method needs no import (`noimport_member`).
2. **Its type** names the origin of its bytes, `CStringSpan[o]`.
   - It is `ImmStaticOrigin` for a literal and a `StaticString`, and the
     bytes of `s` for a `String` `s`. An annotation with another origin is
     `typeMismatch` (`ret_of`, `param_o`). A parameter may leave the origin
     out and takes every text (`param`, `conv_param_c_text`, `bound_imm`).
   - Fields, lists, results and `Optional`s of such a type work as those of a
     pointer do (`field`, `list_of`, `opt_of`, `ret_static`).
3. **How long it lasts.** It refers to the bytes of `s`.
   - `s` lives until the last use of the text (`dies`).
   - A change of `s`, another `as_c_string_span()` included, ends it, and a
     later use is `invalidatedReference` (`change`, `two_live`). So does an
     `append` to the list whose bytes a text made from a pointer shows
     (`from_append_used`). A read of `s` does not (`read_while`), and
     neither does an assignment to one element: the text shows the new byte
     (`from_changed_used`).
4. **What it can do.**
   - `len(p)` and `p.__len__()` count the bytes before the zero byte, not
     the characters (`lit_print`, `lens`).
   - `print(p)`, `String(p)`, `p.write_to(w)` and `"{}".format(p)` write its
     characters (`string_of`, `write`, `fmt`, `joinw`).
   - `repr(p)` lists the bytes with the zero one:
     `CStringSpan([97, 98, 0])` (`repr_sp`).
   - `p == q` and `p != q` compare the bytes, whatever the origins
     (`eq_lit_span`). A `String` or a literal on the right is
     `noMatchingMethod` (`eq_string`).
   - It is copied where a value is, as a pointer is, and by `p.copy()`
     (`copy`).
   - `p.as_bytes()` gives the bytes before the zero byte as a view that may
     only read, for a loop, a subscript, `len`, `String(from_utf8=…)` and its two
     siblings (`from_utf8`, `cstr_m2`, `bytes_*`). It refers to what `p` does.
     `p.ptr()`
     gives a pointer that may only read: an assignment through it is
     `immutablePlace` (`mutspan`, `set_via_unsafe`).
   - `String(unsafe_from_utf8_ptr=q)` reads up to the zero byte at a pointer
     `q` to `c_char` or `UInt8` (`utf8_ptr`), and takes no other text or
     address: `noMatchingInit`. `StringSpan` and `StaticString` have no such
     argument (`utf8_ptr3`, `span_from_*`, `static_*`).
5. **What it cannot do.** `p[i]` is `notAList`, whatever is in the brackets
   (`getitem_*`, `setitem_byte`), `p < q`, a
   loop over it and `if p` are `missingMethod` (`lt`, `iter`, `boolean`),
   `hash(p)` is `typeMismatch` (`hash_alone`), and any other member is `unknownAttribute`
   (`members`, `bytelen`).
6. **A zero byte in a `String`** ends the text for C there, and not the
   `String` (`nul_inside`, `cstr_embedded`).
7. **`c_char`** is a type of its own with the values of an `Int8`: it prints
   and compares as a number, `c_char(200)` is -56, and `Int(c)`, `UInt8(c)`
   convert it (`cchar`).

## Not recorded

- Text whose bytes are not UTF-8, printed as it is. Making a `String` of it
  with `from_utf8=` raises `invalid UTF-8 at byte index 1`.
- `CStringSpan` of memory that has no zero byte, which nothing bounds, and that
  of a part of a `StaticString`, which goes on after the part.

## Status

All steps are done, and `behind.json` lists what the model does not agree on.
