# Functions that the compiler evaluates itself

Probes of `@always_inline("builtin")` (#1819): what the body of such a function may
do. The other forms of `@always_inline`, and the rules for all decorators, are in
[small-forms](../small-forms/README.md#decorators), and the other decorators with
arguments in [decorator-arguments](../decorator-arguments/README.md).

## The rule

The decorator changes nothing in what a program does. It limits the function, whether or
not anything calls it (`x_rec_unused`), to what the compiler can evaluate without
running it: a chain of operations of a processor, without a branch.

1. **Parameters and result** fit in registers: numbers, `Bool`, `SIMD`, a struct that
   is `TrivialRegisterPassable`, a string literal (`c_simd`, `r_pass_*`, `c_strlit`).
   `String`, a list, an `Optional` or a tuple does not (`c_string`, `c_list`, `c_opt`,
   `c_tup`), nor does another struct (`g_mem`). A parameter is borrowed, or `out`
   (`c_out`); `var`, `mut` and `ref` are errors (`c_var`, `c_mut`, `c_ref`). The
   function does not raise (`x_raise`).
2. **Statements**: variables, with or without a type, assignments to them and to their fields, an
   expression alone, `pass`, a docstring and `return` (`s_two`, `s_reassign`, `s_typed`,
   `s_uninit`, `s_expr`, `s_doc`). Any `if`, `while`, `for`, `try` or `assert` is an
   error (`s_if`, `q_ifpass`, `s_while`), and so are `x += 1` and `_ = x`, though
   `x = x + 1` is none (`s_aug`, `s_discard`). A `comptime if` is an error too
   (`s_comptimeif`), a `comptime` constant is not (`s_comptime`). What follows a `return` does not
   count (`q_deadafter`).
3. **Operators**: `+`, `-`, `*`, `&`, `|`, `^`, `<<`, `>>`, comparisons, `-x`, `~x`, `not`,
   `and`, `or` and chains of comparisons on any number type (`op_*`, `un_*`, `s_chain`).
   `/` is one too, but not between two `Int` (`op_UInt8_div`, `q_intdivf`). `//`, `%` and `**` are
   errors (`op_*_fdiv`, `op_*_mod`, `op_*_pow`), except between literals of integers, which are folded
   first (`q_folddiv`, `q_foldmod`, `q_foldpow`).
4. **Expressions**: `a if c else b`, nested too (`s_tern`, `q_tern2`), `x := e`
   (`s_walrus`), and literals of integers and of `Bool`. A literal of a `Float64` is an error,
   also through a constant (`s_float_lit`, `q_cfloat`). `T(e)` is fine when `e` has the
   type `T` or is a literal of an integer (`cv_Int_Int`, `l_*_ctor`), and an error between two
   types (`cv_Int_F`), and for `Bool(b)` (`cv_Bool_Bool`). No list, tuple, text, `print` or index
   (`s_list`, `s_tuple`, `s_str`, `s_print`, `s_index`).
5. **Calls** are of functions, methods, operators and initializers that have the decorator
   themselves, generic ones too (`m_call`, `r_make_built`, `q_gencall`, `q_st_*_b`). Any other call is an
   error (`m_callplain`, `r_make_plain`, `q_genplain`, `q_st_*_p`). A struct's
   `@fieldwise_init` has none (`r_make_fw`).
6. **Recursion**, direct or through others like it, is an error of its own
   (`inlinedRecursion`: `x_rec_unused`, `x_mutual`).

7. **In a type, a constant or a claim its call is its body.** `Array[Int, f(1)]` is
   `Array[Int, 3]` when `f(n)` returns `n + 2` (`ec_short`, `ec_param`, `ec_result`,
   `ec_struct`, `ec_constant`, `ec_where`), with variables, calls of others like it,
   parameters in brackets, names and defaults (`ec_locals`, `ec_nested`,
   `ec_cond_flag`, `ec_static`, `ec_brackets`, `ec_keyword`, `ec_default`, `ec_uint8`,
   `ec_sum`). The function and its struct may have parameters that are types (`tp_*`), and the
   body constants, also one that is a type (`lc_*`). The call of any other function equals only the same call, with
   `@always_inline("nodebug")` too (`ec_plain*`, `ec_nodebug`, `ec_struct_plain`).

   The scope of the call finds the function: a nested one counts, and hides the one of the file, as a parameter does (`sp_hidden*`,
   `sp_nested*`). `Self.f(1)` and `T.f(1)` are static methods of the struct that the name stands for (`sp_self`, `sp_type_param`).

The error comes at the end of the function's body: after its own type errors (`x_type`,
`x_conv_unknown`), before what its paths do (`x_uninit`, `x_noret`), and before any error of a later
function (`x_type_after`). The first such function in the program is reported (`x_two`).

## Probes

`c_*` are conventions and types of the parameter, `r_*` structs that fit in registers, `op_TYPE_*` and `un_TYPE_*` operators,
`cv_TO_FROM` conversions, `l_TYPE_*` literals, `m_*` methods, `s_*` statements and
expressions, `k_*` which function carries the decorator when one calls another, `g_*` generic functions, `x_*` the order of the
errors, `q_*` combinations, and `ec_*` and `sp_*` calls in types.

## Status

The model follows these rules. `behind.json` lists what it leaves out: a parameter of the type
`StringLiteral` (`c_strlit`, `tp_strlit`), a constant of a type parameter in such a body (`tp_member`), a call in a type of an overloaded function (`sp_count`) or of one whose body or default
names a constant from outside it (`sp_const*`), such a call in the subscript of an array, past its end (`sp_subscript*`), and the class of the error of a constant made from an argument (`lc_dynamic`).
