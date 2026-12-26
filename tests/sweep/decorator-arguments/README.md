# Decorators with arguments

Probes of `@unavailable`, `@stable`, the arguments of `@align` and of unknown
decorators (#1819). The rules for all decorators are in
[small-forms](../small-forms/README.md#decorators), and
`@always_inline("builtin")` is in [builtin-inline](../builtin-inline/README.md).

## The rule

### `@unavailable`

1. It stands on a function or a method, also of a trait, and not on a struct, a trait or a
   constant (`un_t`, `un_c`, `un_tm`). It has one argument: a text, alone or as `reason="…"`, or `use=f`
   (`un_f_*`).
2. The body is `...`, after a docstring too (`un_dots_line`, `un_doc`). Any other is an error, also
   when nothing uses the function (`un_body`, `un_pass`). The body is not checked otherwise, so
   it need not return a result (`un_none`), while without the decorator it must
   (`un_noun_dots`). The signature is checked as always (`un_sig`, `un_param`).
3. Any use is an error of the class `unavailableFunction`, whose message is the text: a call, and the function as a
   value (`un_value`), in a function that nothing calls (`un_unreached`) and in dead code
   (`un_dead`, `un_afterret`). The error has its place in the body in the order of the text, among
   the errors of types (`un_order_type2`), and so before what the paths do
   (`un_order_flow`). An argument that does not fit comes first (`un_args`).
4. Overloads are chosen without looking at it. So a call that fits the unavailable one best is an error
   though another would do (`un_over_conv`), and a call of another is fine (`un_over`).

### `@stable`

It has no parentheses, or `since="…"` with a version: `"1.0"`, not `"abc"` or `1.0`
(`st_f_*`). `recursive=True` is only for imports (`st_f_recursive`). It stands on a
function, a method, a struct, a trait and a constant (`st_i_*`, `st_m_*`, `st_s_*`,
`st_t_*`, `st_c_*`), and changes nothing.

Only one of `@deprecated`, `@stable` and `@unavailable` may stand on a declaration (`st_dep`,
`st_unav`, `un_dep`), as often as one likes (`st_dup`, `un_dup`).

### Before an import

Before a `from` import, at file scope or in a function, two decorators may stand,
`@stable(recursive=True)` and `@__doc_inline`, in any order and number (`im_*`). They change nothing.
Both need names that stay as they are: neither may stand before `from m import *` or
`from m import x as y`, though `x as x` is fine. Before an `import m` no decorator may stand.

`@stable(recursive=e)` with anything but `True` for `e` is an `invalidDecorator`, which comes before
every other error of the program. Everything else is a syntax error: another decorator, and
`@stable` with no argument, with `since=` or with several.

### `@align(e)`

`e` is computed: `2 ** 3`, `16 // 2`, a constant, a parameter of the struct (`al_pow`, `al_div`,
`al_cname`, `al_param`). It must be a power of two up to 2 to the power of 29 (`al_three`, `al_zero`,
`al_neg`, `al_big`). A `Float64` passes unchecked, also 1.5 (`al_flt3`, `al_flt15`). A `Bool` or a
text is `missingMethod` (`al_boolean`), and a name that nothing declares `unknownVariable`
(`al_name`). With a parameter the value is checked when the struct is instantiated
(`al_param_bad`).

### Unknown decorators

Whatever its arguments are, the name of the decorator is what is unknown: `@nosuch(zz)` reports
`nosuch` (`x_f_zz`, `x_s_zz`), and `@no.such(1)` reports `no` (`x_f_dotc`). `@f(1)`, where `f` is a function, is a call
that must fit `f` (`x_f_f1c`). Before a function, `@a.b`, `@a[3]` and `@"a"` are syntax errors, which are in
`tests/parse/decorators.cases.json` with the decorators that may not stand before a variable, a
field or a constant. Before a struct they are not (`x_s_dot`, `x_s_idx`, `x_s_str`).

On a function or a method the error comes after those of the signature and the body
(`late_1`, `late_12`, `late_m1` to `late_m4`), and before what is found only once all types
are right: a missing result (`late_11`) and a use of a moved variable (`late_m5`). It comes
before those of the next declaration, also one of the same name (`late_4`, `late_m6`, `late_m7`).
A name that is something else, `@Int`, does the same (`late_14`, `late_15`).
A body that calls such a method goes on, and its own errors are first (`late_u1` to `late_u6`).

## Probes

`un_*` are for `@unavailable`, where `un_f_*` has the decorator unused and `un_u_*` used, `st_X_*` for
`@stable` on a function (`f`), an initializer (`i`), a method, a struct, a trait and a constant,
`im_*` for decorators of imports, `al_*` for `@align`, `k_*` for decorators of constants, `late_*` for the place of the error of an unknown decorator among others, and `x_f_*` and `x_s_*` for unknown decorators, and known
ones with odd arguments, on a function and on a struct. The text of an `@unavailable` in these programs
starts with `unavailable: `, by which `tests/conformance/diagnostics-decorators.json` knows
its message.

`@unavailable` on `main` crashes the compiled program, so it is not recorded.

## Rejections with no class

| Diagnostic | Probe |
| --- | --- |
| function instantiation failed, by the note "struct alignment must be a positive power of 2" | `al_param_bad` |

## Status

The model follows these rules. `behind.json` lists what it leaves out:

- an alignment that is a parameter, whose value it does not check (`al_param_bad`).
