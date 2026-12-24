# Feature: using views of a text

Part of the feature "text methods, views of a String, t-strings and
characters" (#1820), whose first page is
[string-methods](../string-methods/README.md). It covers what a program does
with a view once it has one, where
[string-spans](../string-spans/README.md) and
[text-iterators](../text-iterators/README.md) say how to get one: `in`, unpacking, loop
variables, generic functions, lists of views, `repr`, and `StaticString` as a
key. A few probes about `Codepoint` and about lists of structs came up on the way.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **`a in b` for texts.** Each side may be a `String`, a `StringSpan`, a
   `StaticString` or a literal (`in_1`, `in_5` to `in_8`, `inlit*`). A number or a
   `Codepoint` on the left is `typeMismatch` (`in_2` to `in_4`). For a list, a set or a
   dictionary of `String`s, a view on the left is `typeMismatch` (`in_14` to
   `in_16`, `in_18`), and for a tuple it is `violatedConstraint` (`in_17`). A literal takes the type of the key, so `"a" in d` works where
   the keys are `StaticString`s, and a `String` does not (`hs_2`, `hs_4`,
   `hs_14`).
2. **A loop variable that is not `var` cannot change.** Over views, characters or
   bytes, also with `enumerate` and `zip`, an assignment, `+=`, a `mut`
   argument and an unpacking into it are `immutablePlace` (`lv_1` to
   `lv_18`, `ln_3` to `ln_29`). An error in the new value comes after it (`ln_3`,
   `ln_4`). `for var c` can change (`lv_4`, `ln_20`), and so can another
   variable that holds the view, or a `ref` to it, which changes only the
   name's own copy (`ln_1`, `ln_7`, `ln_16`).
3. **Unpacking.** `var a, b = parts[0], parts[1]` makes a variable of each
   part, with the origin of what each shows (`un_1`, `un_6` to `un_8`). The parts are
   evaluated in order before the first is stored (`un_38`), so `a, b = b, a`
   swaps (`un_4`). One view and one value of another type mix
   (`un_2`, `un_40`, `un_44`). A variable moved in the same tuple that a view shows is
   `argumentExclusivity` (`un_43`), and so are two parts of one list that may
   change (`un_15`, `ln_8`). A number of names that is not that of
   the parts is `invalidType` (`un_31`, `un_32`).
4. **`String` methods.** `s.append(c)` takes one `Codepoint` and nothing else
   (`app_*`). `s.reserve_bytes(n)` changes nothing that a program sees, but ends the
   views of `s` as any change does (`res_*`). `sep.join` takes a list of
   anything that is `Writable`, characters and views among them, and no iterator
   (`jo_*`).
5. **`Codepoint.from_u32(n)`** takes a `UInt32` and gives an `Optional`,
   empty for a surrogate and above `0x10FFFF` (`on_4` to `on_16`). `Codepoint`s
   compare, sort and go to `min` and `max` (`cc_*`, `sortcp*`).
6. **`x is None`** works on any expression of an `Optional` type (`on_1` to
   `on_3`).
7. **`List(x)`** of a number, a text or a view is `noMatchingInit`; of a list literal it
   is that list (`li_*`, `los`).
8. **`==` and `!=` of lists** need elements that are `Equatable`, else
   `violatedConstraint` (`ls_1`, `ls_4`).
   - `==` calls the elements' `__ne__`, or `not __eq__` where they have
     only that one, in order up to the first difference (`ls_2`, `ls_3`).
   - Two lists of views have one type only if they show the same text;
     otherwise `==` is `typeMismatch` (`lw_22`, `lw_23`, `rp_19`, `rp_20`).
     A list literal of literals fits a list of `StaticString`s only (`ls_8`, `ls_17`).
9. **A view as a type argument.** `StringSpan` and `Span` are `Writable`,
   `Equatable`, `Hashable`, `Copyable`, `ImplicitlyCopyable`, `Movable` and
   `Deinitable`; a `Span` is `Sized` too, and neither is `Comparable`
   (`wr_*`, `ct_*`). A generic function that gives back its argument's type
   gives a view with the same origin (`wr_12`, `wr_28`).
   A `var` parameter `Some[Writable]` that nothing destroys is
   `missingExplicitDestruction`, as for every type (`wr_17`).
10. **A list of views changes as any list does** (`lw_*`, `rp_14`, `rp_15`): `append`, `insert`,
    `pop`, `reverse`, `clear`, `extend`, `+`, `+=`, `copy` and `l[i] = v`. What
    comes in must show the same text, else `typeMismatch` (`lw_7`, `lw_8`), and a
    change of the text ends the list and what was taken out of it (`lw_9`,
    `lw_10`).
11. **`repr`** quotes a view as it does its text. The type's name is
    `StringSpan[{}, {}]` for `StaticString` too, and inside another type
    `std.collections.string.string_span.StringSpan[{}, {}]`; that of a
    character is `Codepoint(97)`, and its type has no brackets (`rp_*`, `hs_7` to `hs_11`).
12. **Keys.** A `StaticString` and a view hash as the `String` of the same
    text (`hs_1`). A literal passed to `get`, `pop` or `[]` becomes the key's
    type (`hs_3`, `hs_12`), but one inside a tuple stays a literal:
    `typeMismatch` (`hs_5`).

## How it was checked

The probes came in several rounds, each one after the model had been changed to follow the
rule so far. Where the model gives an answer, it is the recorded one, but for the
programs below.

## Status

[behind.json](behind.json) lists the probes on which the model is behind:

- anything that changes or copies a list of views, and a generic function that
  returns a view, which the model says it does not cover (`lw_*`, `wr_12`, `wr_28`);
- a struct and a `comptime` constant of one name, which is `duplicate` (`m1`, #1597);
- `<` on arrays of tuples, which the model rejects (`ls_21`, #2060);
- `Span`s in `repr`, constants that stand for a type of views, unpacking into a nested
  tuple or from a `ref` to one that holds views.
