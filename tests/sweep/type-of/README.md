# Feature: `type_of`

The part of the feature of #1946 about `type_of(e)`, the type of an
expression ([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
What a program can ask of a type once it has one is in
[reflection](../reflection/README.md).

In one sentence: `type_of(e)` is a type, the one `e` has as an expression;
`e` is checked as if it stood there and never runs.

## Rule

1. **Where it may stand.** Wherever a type may: on a variable, a parameter
   and a result, after `out` and `raises`, inside the brackets of another
   type, as a `comptime` name, and before a dot or a call
   (`use_list`, `use_ret_ty*`, `use_arg_ty*`, `ta_out`, `ta_raises`,
   `use_alias*`, `use_static`, `use_ctor*`). So `type_of(x)(7)` creates a
   value, `type_of(p).n` is the parameter `n` of the type of `p`, a constant,
   and `type_of(x).k` a member of its struct (`use_param*`, `ta_arr`,
   `use_ret_param*`). In a signature, `e` may use the parameters before it,
   not those after (`use_ret_ty_later`); in a method, `self`
   (`use_self`). A field's type cannot name another field
   (`use_field_ty_other`).
2. **`e` is checked in full.** Its names, types, arguments, permissions,
   implicit copies and exclusivity give the errors that they give anywhere,
   at the place where `e` stands and so before those of the value that is
   assigned (`use_err_*`, `ev_excl`). A name declared later, the variable's
   own included, is unknown (`use_self_ref`, `ta_undef_local`).
3. **`e` does not run.** It prints nothing and changes nothing
   (`ev_call`, `ev_nested`, `ev_mut`, `ta_mut_borrow`). It may call a
   function that raises where nothing may raise (`ev_raise_noctx`,
   `use_alias_raising`).
4. **`e` is not a use.** A variable in it needs no value, and may have been
   moved away (`use_uninit`, `use_moved*`); `a^` in it moves nothing
   (`ev_move`). A value dies after its last use elsewhere, even when a later
   `type_of` names it (`ev_var_dead`, `ev_var_last`, `use_static_dead`,
   `ta_dead_owner`).
5. **The type of a variable, a call, a member, an operator** is the usual
   one. A reference has the type of what it refers to (`ty_ref_*`,
   `ty_elem`, `use_eq_ref`). A type that holds an origin holds that of `e`:
   a `Pointer` to `z` is not of the type of a `Pointer` to `x`
   (`ty_ptr*`). A function has its own type, `def e(n: Int) thin -> Int`,
   which another function of the same shape does not have (`ty_fn*`). So has a
   function of the library that is declared once, under its name or that of its
   module, `type_of(std.math.sqrt)`; the name of several functions is
   `ambiguousCall` (`tf_*`). A variable of such a type is another name of the function,
   which may have parameters in brackets (`tf_open`, `tf_chr`).
6. **A literal keeps its literal type** (`lit_*`, `lv_*`):
   - `type_of(3)` is `IntLiteral[3]`, whose one value is `3`: `4` does not
     convert, and `y += 1` on such a variable is rejected. So with `1 + 2`,
     `-3`, `2.5`, `"a"` and an untyped `comptime N = 3`.
   - Everything that turns a literal into an ordinary value does so here:
     `x + 1`, `1 if c else 2`, `1 < 2`, `[1, 2][0]`, and `N` when it is
     declared `N: Int`. `[1, 2]` is `Array[Int, 2]`, so a list of three does
     not fit, `(1, "a")` is a tuple of an `Int` and a string, and `[]` has no
     type (`lit_empty_list`). A copy of a variable of literal type is an
     `Int` (`lv_copy`).
   - As the value of a type parameter, a literal type becomes the ordinary
     one: `List[type_of(3)]` is `List[Int]`, and `g[type_of(3)]()` runs `g`
     for `Int` (`ta_list`, `ta_opt`, `ta_gen*`, `ta_struct`,
     `lit_int_arg`). In `conforms_to(type_of(3), Comparable)` and
     `type_of(3) == Int` it does not, so both are false (`ta_conf`,
     `ta_eq`).
   - `None` has a type of its own too, which is not `NoneType`: only `None` and what
     holds it convert to it, and it converts to `NoneType` (`no_*`). In
     `List[type_of(None)]` it is `NoneType`.
   - A type that no declaration makes, that of `None` or of one function, conforms to
     no trait in `conforms_to`, not even to `AnyType`. But it fits a parameter whose
     bounds are `Copyable`, `Movable`, `ImplicitlyCopyable`, `Deinitable` or `AnyType`
     (`nb_*`). Its name is `std.builtin._stubs.__MLIRType[<unprintable>]`.
7. **The type of a type** is one that no value has: `type_of(Int)` is
   `AnyStruct[Int]`, `type_of(K)` for a trait is `AnyTrait[K]` (`ty_int`,
   `ty_struct_in`, `ty_trait`, `use_type_of_type_of`). `type_of(x)` is itself
   a type, so it cannot be stored in a variable or printed (`use_print`).
   A module has no type that a declaration can name: `type_of(m)` is
   `valueAsType` there (`mt_*`, `ty_module`).
8. **As a claim.** `type_of(x) == type_of(y)` and
   `conforms_to(type_of(x), K)` are known at compile time, and the second
   proves that `x` conforms to `K` as `conforms_to(X, K)` does for its type
   `X` (`use_eq*`, `use_conf*`;
   [comptime-params](../comptime-params/README.md), points 8 to 11).
9. **Form.** Exactly one expression in parentheses; a comma may follow it
   (`ta_paren_comma`, `ta_two`, `ta_empty`). `type_of` is a word of the
   language: only a method may have that name (`tn_method`). `reflect` is an
   ordinary name (`tn_reflect`).
10. **A parameter of the type of a literal**, `def f(a: IntLiteral)`, with
    `FloatLiteral` and `StringLiteral` alike, stands for the literal that the call
    gives (`lt_*`):
    - In the body `a` is that literal: `var x: Int8 = a` rounds it as it would
      `300`, `a + 1` is exact, and it can be passed on to another such parameter
      (`lt_i10`, `lt_k9`). But it is a variable, so `comptime k = a` is `dynamicError`
      (`lt_k13`, `lt_k14`), and only the same literal can be assigned (`lt_k12`).
    - A literal, an operation on literals and an untyped constant fit
      (`lt_k20`, `lt_k22`), and a literal is the default value too (`lt_k10`). A value of
      the run, or a literal of another kind, is `typeMismatch` (`lt_i4`, `lt_i9`,
      `lt_i12`, `lt_k6`, `lt_k33`); only `3` becomes a `FloatLiteral` (`lt_k7`).
    - Among overloads, `f(3)` picks `a: IntLiteral` before `a: Int` when the other
      arguments fit both with the same conversions (`lt_i7`, `lt_k1` to `lt_k5`, and
      `litint_*`, `littext_*` in [overload-conversions](../overload-conversions/)):
      that `3` becomes an `Int` counts less than any other conversion.
    - `f[n: IntLiteral]` takes a constant literal, of which `n` is the ordinary
      value (`lt_k35` to `lt_k40`).
    - `IntLiteral` alone is an open type, so it is none for a result, a field, a constant
      or the elements of a list (`lt_k21`, `lt_k23`, `lt_k24`, `lt_k31`), and
      `invalidType` for a variable with no value (`lt_bare`).
    - No value has it either, so `var x: IntLiteral = 3` is `typeMismatch`, as is
      `IntLiteral[_]` (`lt_int`, `lt_open`), after the errors of the value itself
      (`lt_error_first`). Only a conversion gives the parameter a value:
      `var x: FloatLiteral = 1` is the literal `1.0` (`lt_float_of_int`).

11. **The order of declarations does not matter** (`od_*`). A signature that asks for
    the type of a call needs the signature of what it calls, which may stand later in
    the file, in another struct, or ask for a type itself (`od_same_up`, `od_same_down`,
    `od_chain3`, `od_fun_later`, `od_static_later`, `od_trait`). So with a subscript, an operator and
    `len` (`od_index`, `od_op`, `od_len`).
    - All functions or methods of one name are read together, since a call chooses among
      them. So a method that asks for the type of a call of its own name is
      `recursiveStruct`, though another overload is meant (`od_over_self`), and one
      with overloads that ask for something else is fine (`od_over_other`, `od_over_read`,
      `od_over_fun_later`).
    - Signatures that need one another are `recursiveStruct` too (`od_rec*`, `od_fun_rec`,
      `od_fun_self`).
    - Any other error is the one that the expression has once all is read (`od_wrong_*`). A signature that needs
      one with an error has that error too, through any number of others (`oc_err_*`).
    - **Constants.** The value of a constant may need such a signature, and a field, a parameter, a result or
      another signature may need the constant: `comptime N = dim(2)` with `def dim(n: Int) -> type_of(n)`, in
      `def f(b: Buf[N])`. The three may stand in any order, and the call may stand in the brackets itself (`oc_*`).
    - **Calls without a name.** An expression also needs the methods that it calls without their names: `__call__` for
      `Adder(2)(3)`, `__bool__` for a condition, `and` and `not`, `__contains__` for `in`, `__lt__` for `a > b` and
      `max(a, b)`, `__len__`, `__int__`, `__abs__` and the operators (`im_*`). Such a method may stand later in the file
      and ask for a type itself (`im_call_chain`, `im_lt_needs_call`).
    - A struct that conforms to `Comparable` may have a `__lt__` whose signature asks for the type of an expression on
      `self`: `-> type_of(self.by < o.by)` (`im_lt_*`). It may even use `max(self, o)` or `self > o` (`im_max_recursive_lt`,
      `im_gt_recursive_lt`), but `self < o` is `recursiveStruct` (`im_self_recursive_lt`).
    - **Inside one struct** a later method may need such a method for its own signature, by a constant in brackets or the
      call of a static method: `-> type_of(self.data[0])` above `-> Matrix[Self.cols, Self.rows]` (`st_*`).
    - The methods of an [extension](../extensions/README.md) follow the same rule (`ex_*`). A signature that is needed early
      still sees only the extensions that are known where it stands (`ex_writable_above`).

Points 3 to 5 were tested on random expressions: for 150 of them,
`var y: type_of(e) = e` and `var y = e` behaved alike in all, 20 of which are
`random_*`.

## Errors with no class

These are recorded without a class, until the model step gives them one.

| Program | Message | Class to use |
|---|---|---|
| `var y = type_of(x)` (`use_var`) | dynamic type values not permitted yet; try creating a 'comptime' instead of a 'var' | `typeAsValue`, new |

`type_of x`, `type_of(*[1])`, `type_of(q := 3)`, `type_of(x=x)` and a lambda
without types are errors of syntax (`ta_noparen`, `ta_star`, `ta_walrus`,
`use_kw`, `use_lambda`), and so is `var y: type_of = 4`
(`syntax_prose_ta_name_only` in `tests/parse/`). `ta_noparen`, `ta_star` and
`use_kw` are in `tests/parse/comptime.cases.json`, with the line of the error.

## Probes

`use_*`: where it stands and what `e` may be; `ev_*`: what does not
happen; `lit_*`, `lv_*`, `ta_*`: literals and forms; `ty_*`: which type;
`lt_*`: parameters of the types of literals; `tn_*`: the name; `od_*`: signatures
that need others, `_first` and `_later` for where the other stands; `oc_*`: constants, fields and
signatures that need such signatures; `im_*`: methods that are called without their names;
`st_*`: methods of one struct that need one another; `ex_*`: the same with
extensions.
Most name their types with [reflection](../reflection/README.md).

## Status

`behind.json` has what the model still gets wrong, among it (#2501):

- `type_of` of a call in a constant of the file (`od_alias`), where the call's own result is a `type_of`;
- a result that is the type of a literal (`od_fun_none`, `ex_writable`);
- the type of a pointer to a variable of the function around, for a parameter of a nested
  function (`od_vari_ptr`, `od_one_ptr`);
- `type_of(3 if V(3) == V(3) else 4)`, whose condition is known: the model takes it for the type of a literal (`im_eq_ask`),
  and the member `_mlir_value` of a number (`im_index`), both outside the subset;
- `type_of(m[0, 0])`, a subscript with several indices, which the model takes for a type with arguments, a
  `valueAsType` (`st_pair_*`);
- `type_of(Int(self))` in the signature of `__int__` itself, and the same for `len(self)` and `Bool(self)`: the compiler
  knows the type of such a call without the method, and the model looks for the method (`st_int_of_self`, `st_len_of_self`,
  `st_bool_of_self`, `st_len_and_int`). `not self` in `__bool__` is `recursiveStruct` in both (`st_not_self`);
- `__eq__` whose result is the type of a literal, outside the subset (`st_eq_of_method`);
- which of two errors comes first, when a method of one struct needs one of another that has an error of its own
  (`im_two_errors`).
