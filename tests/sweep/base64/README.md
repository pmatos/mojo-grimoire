# Feature: Base64 and Base16

The probes of #2511, steps 1 to 3 of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They cover the four functions of `std.base64`. Texts, lists and views of bytes,
errors and overloads are settled features that the probes combine them with.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was "what Python's `base64` does, with an error for every bad input".
Encoding held. Decoding did not: an `=` ends the input in silence, and elsewhere
it is a value.

1. **The names.** `b64encode`, `b64decode`, `b16encode` and `b16decode` are
   functions of `std.base64` and of `std.base64.base64`, which a file imports in
   any of the usual forms (`n_*`). `b64encode` has three forms, so it is no value by
   itself (`n_value_overloaded`), but it fits where a type of functions chooses one
   (`a_fn_enc_over`). The others are values (`n_value`, `n_given`, `a_fn_dec`).
2. **`b64encode`** takes, and no other call fits, which is `noMatchingInit`
   (`e_none`, `e_three`, `e_int`, `e_codepoint`, `e_optional_bad`, `e_brackets`,
   `a_tup`, `a_none`, `a_simd`):
   - `input_string`, whatever converts to a `StringSpan`, and gives a `String`
     (`e_lengths`, `e_wide`, `e_static`, `e_string_slice`, `e_kw_string`). A
     t-string is not one of these (`e_format`);
   - `input_bytes`, whatever converts to an `ImmSpan[UInt8]`: a list, an array, a
     view, or a list literal of numbers (`e_bytes`, `e_array`, `e_part`, `e_list_lit`,
     `a_list_vars`, `e_kw_bytes`). Another type of elements does not fit (`e_list_int`,
     `e_list_int8`);
   - `input_bytes` and a `result`, a `String` that can change, and gives nothing. The
     text **replaces** what `result` held, also when there are no bytes (`e_into*`,
     `a_kwmix`, `c_field`, `c_list_into`, `a_fields`). A temporary value, a parameter that
     is only read or a `StaticString` does not fit (`e_into_fixed`, `a_imm`, `a_static_out`),
     and `result` cannot be what the bytes belong to: `argumentExclusivity`
     (`e_into_self`).
3. **The text** has four letters for every three bytes, each for six bits, of
   `A-Za-z0-9+/` in this order. One or two bytes at the end are filled up with bits
   that are 0, and `=` stands for each missing letter (`e_all_bytes`, `random_enc_*`).
   There are no line breaks.
4. **`b64decode(str)`** takes a `StringSpan` and gives a `List[UInt8]`. It can raise, so
   a call needs a place that can (`d_no_raises`), and a constant is none
   (`d_comptime`). Bytes do not fit: `typeMismatch` (`d_bytes`, `d_list`, `a_dec_lit`).
   1. White space is left out first, wherever it stands: the blank and the
      characters 9 to 13, and no other (`d_space*`).
   2. The number of bytes left must be divisible by 4. Otherwise it raises
      `ValueError: Input length 'N' (ignoring whitespace) must be divisible by 4`, before any
      character is looked at (`d_length_errors`, `d_bad_length_first`).
   3. They are read four at a time. All four are checked first, in order: a letter is
      its six bits, an `=` is 0, and another byte raises
      `ValueError: Unexpected character 'C' encountered` (`d_bad`). `C` is the character whose
      number is that byte, so of a wider character it shows the first byte
      (`d_bad_shown`).
   4. The four give three bytes. With an `=` in the third place they give only the first
      byte, with one in the fourth place the first two, and **then decoding ends**:
      what follows is never read, be it more text or a wrong character (`d_pad_ends`,
      `d_pad_then_bad`). An `=` in the first or second place is no padding, only the
      value 0, so `====` is the byte 0 (`d_pad_early`).
   5. Bits that no byte needs are dropped, also when they are not 0 (`d_low_bits`).
5. **`b16encode(str)`** takes a `StringSpan` and no bytes (`e_16_bytes`), and gives two
   digits for each byte, `0-9A-F`.
6. **`b16decode(str)`** reads these back, as a `List[UInt8]`. An odd number of bytes
   raises `ValueError: Input length 'N' must be divisible by 2` (`h_length_errors`).
   Then each character must be one of `0-9A-F`, in order, with the same error as
   above for another (`h_bad`, `h_bad_shown`). Small letters and white space are wrong
   characters (`h_lower`).
7. **The errors** are of the type `Error` (`d_error_held`, `d_error_twice`).
8. **At compile time** all work but `b64encode` of one byte or more, which is
   `failedEvaluation`, in each of its forms, where the computation reaches it (`ct_one`,
   `ct_long`, `ct_into_bytes`, `ct_reached`, `c_comptime_if`). No bytes work (`ct_empty`,
   `ct_into`, `c_comptime_func`). A constant that nothing uses is not computed (`ct_unused`), and a type error
   comes first (`ct_then_type`).

In everything else these are functions like those of a program: the result of a call
is a new value, so the argument may end before it is printed (`c_deaths`), and a
variable that is read by the call cannot take its result where the view of the
argument lasts as long (`c_same_out`, `c_same_out16`).

## Compiler bugs

Two likely ones, not ruled yet; the model follows the pin.

- What point 4.4 says of an `=` contradicts the documentation of `b64decode`, which has it raise
  for every wrong character
  ([issue-2511-padding](../../../docs/conformance/compiler-bugs/issue-2511-padding.json)).
- `b64encode` fails at compile time, point 8
  ([issue-2511-constant-encoding](../../../docs/conformance/compiler-bugs/issue-2511-constant-encoding.json)).

## Predictions

- A script with point 4 gave every result of 3,000 random texts of up to 12 characters, and
  Python's `base64` that of `b64encode` for 200 random lists of 0 to 199 bytes.
- The model and the compiler print the same 670 lines for a program that makes random
  texts, digits and lists and calls all four functions on them.

## Probes

`encoding`, `decoding_*` and `base16` hold the values and errors, `arguments` what the
calls take, `names` the imports, `compile_time` point 8 and `contexts` the functions
inside other constructs; `random_*` are the random inputs. The model agrees with all but four, which are gaps of other features
(#2501): a list literal given to several functions (`a_lit_f`, `e_list_empty`), a `String`
of bytes that are not UTF-8 (`a_nonutf`), and an import of a name from a module whose
names the model does not know (`n_hidden`).

`n_old`, `n_missing` and `n_hidden` are rejections of an import, whose messages have no
class.
