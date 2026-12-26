# Feature: braces with names

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
`{x=1, y=2}` holds values, and at least one has a name. Braces whose values have
no names are lists, sets and dictionaries ([dict](../dict/README.md)).

## Rule

1. **`{…}` is a call of the type that is expected where it stands.** `var p: Pt = {x=1, y=2}`
   is `Pt(x=1, y=2)`, and so is a returned value, an argument, an element of a list,
   a default value, a constant, a part of a tuple and a value in other braces
   (`va_*`, `nm_*`). The values run in the order of the text (`va_arg_order`).
2. **What an initializer lacks is `noMatchingInit`**, also a name given twice and a value
   without a name after one with a name, which are syntax errors in a call (`er_*`,
   `ov_dup`, `va_mix`). Values without a name fill the first parameters, wherever they stand.
3. **With no type expected, the values are read first**, and then the braces are an
   `invalidType` (`no_stmt`, `no_stmt_un`). `print` takes a value of any type and
   gives `typeMismatch` (`no_print_mix`).
4. **A function with several declarations** is chosen by whether the type of a parameter has an
   initializer for these names and values (`ovf_*`, `ovt_type`, `ovt_var`). How well
   they fit does not count: `{x=1}` for a struct of an `Int` and one of a `Float64` is
   `ambiguousCall` (`ovt_conv`, `ovt_amb`). None that fits is `noMatchingInit` (`ovt_none`).
5. **A type parameter** gets no type from braces, only from an argument before them:
   `g(Pt(1, 2), {x=1, y=2})` runs and `g({x=1, y=2}, Pt(1, 2))` is `typeMismatch`
   (`gen_*`, `nm_trait`). The parameters of a struct are found from the values: `var b: Box = {v=1}`
   (`bx_*`).
6. **The value is new.** A `ref` or `read` parameter takes it, a `mut` one is `immutablePlace`
   (`nm_refp`, `nm_mut`). Values in nested braces are made in the order of the parameters
   that take them (`dt_nest`).

7. **Where no type is expected** the braces are no value, but what is wrong around them comes first
   (`no_*`, `untyped*`). An operator that the type on the left lacks is `missingMethod`, one with several
   methods, as that of a literal, `noMatchingMethod`, and one with one method `typeMismatch`. A function of the
   library that is declared several times is `noMatchingInit`, and one declared once `typeMismatch`.
   An unknown name inside the braces comes before all this.

## Where the model is behind

- Another error is found first in `{…}^` (`va_xfer`) and `{…} in xs` (`untyped2_c5`).
- Nested braces are made in the order of the text (`dt_nest`).
- A type parameter takes its type from an argument after the braces (`gen_trait2`, `nm_trait`), and
  one of the struct that a parameter has is not found (`bx_arg`).
- `{3}` for an `Int` among several declarations (`ovf_cnt`), `Optional[Int]` as `{value=10}`
  (`er_opt_val`), and `{*t}` (`nm_star`).
- `{length=3}` is taken for the size of an allocation (`nm_length`, `nm_paren_mem`).
