# Feature: structs with parameters

A feature of the rule loop (#1814)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
struct with a type parameter, `struct Box[T: Copyable & Deinitable]`, or a
value parameter, `struct Parser[PAR: Bool]`. The rule of the whole feature
starts in [comptime](../comptime/README.md), and that of parameters is in
[comptime-params](../comptime-params/README.md). What a trait bound lets the
code of the struct do with a `T` is the rule of generic functions
([traits](../traits/README.md), #1333).

## Rule

**A struct with parameters is one ordinary struct for each set of values it
is used with.** `Box[Int]` behaves as a struct `Box_Int` written out with
`Int` for `T` would: its copies, moves, deaths, conformances and constants
are those of the written-out struct, but for the copies of point 8. 300 random programs were compared with
their written-out form, and all behaved alike (`random_*`, 50 of them). The
points below are what the written-out form does not show.

1. **Declaring.** Inside the struct a parameter is `Self.T` or `Self.n`; the
   bare name is rejected (`bare_T`, `value_bare`), also where the file
   declares that name: it stands for the parameter in a type, a value and a
   call (`qa_4` to `qa_6`, `qa_11`). A variable, a parameter of a method or one
   in its brackets may not have it (`qa_1` to `qa_3`). It has the name of no
   field (`field_shadow`). A field of type `T` needs a `T` that can be
   destroyed (`no_deinit`), and a type written without its parameters is no
   type of a field or of a result (`ann_unbound_in_field`,
   `ann_result_unbound`, `self_bare`); inside the struct, `Self` is the type
   with its own parameters. The type of a value parameter, and what its
   default names, may be declared further down in the file (`lt_*`).
2. **The struct is checked once**, used or not, with the parameters
   standing for unknown values, by the rule of a generic function: only what
   the bounds promise is allowed (`body_err`, `body_plus`, `T_nocopy`).
   `Self.k` may be computed from the parameters (`ct_member*`), and a
   `comptime assert` in a method is tested for each set of values whose
   method is reached (`ct_member_assert_bad`).
3. **Naming a type.** `Box[Int]`, `P[3]`, `P[n=3]` and `P[N]` for a constant
   `N` name one struct each, with the rule of binding of parameters,
   defaults included (`box`, `value`, `value_const`, `default*`). The error
   of a wrong value is reported at the value (`wrong_kind`,
   `wrong_type_ann`, `too_many`, `var_param`, `uncop_type_only`,
   `box_trp_string`). A struct with no parameters takes no brackets
   (`plain_subscript`).
   The brackets take types of the library too, `Box[Optional[Int]]`
   (`arg_*`). A name that nothing declares is reported before any bound, also
   when it stands inside another type (`arg_unknown*`).
4. **Creating a value.** `Box[Int](3)` gives the parameters, and `Box(3)`
   infers them from the arguments of the constructor (`fieldwise`,
   `nested`). `var b: Box = e` takes them from the type of `e` (`no_param`). When an argument does not fit, or a parameter is
   left without a value, it is `noMatchingInit` (`fieldwise_mix`, `uncop`,
   `value_missing`). The type of the variable infers nothing, so
   `var c: Box[UInt8] = Box(3)` is a `Box[Int]`, which does not convert
   (`ann`). Brackets after a struct without parameters are `arityMismatch`, also when an initializer
   would take the arguments (`brackets_of_plain_struct`).
5. **Two instances are two types**, with no conversion between them
   (`ann_mismatch`, `value_distinct_bad`). They are one type when the
   parameters are the same, by point 12 of
   [comptime-params](../comptime-params/README.md).
6. **Using one.** `b.n` reads a parameter as a constant (`param_access`).
   A parameter of a function may have the type `Box` with no brackets: the
   function then has the open parameters of `Box` itself, and one copy for
   each (`fn_over_auto*`). Methods may add parameters of their own
   (`method_generic`, `param_method_param`). Static methods, traits, lists
   of instances and instances of instances work as for any struct
   (`static`, `trait_impl`, `sized`, `in_list`, `list_of`, `nested`).
7. **Printing** an instance of a struct that is `Writable` with no
   `write_to` shows its parameters in the type's name, as in
   `P[4 : SIMD[DType.int, 1]](a=1)` and `P[SIMD[DType.int, 1]](a=1)`
   (`writable*`). `repr` and `String` give the same name (`name_repr*`,
   `name_string_of`), all parameters stand in it, the ones with defaults too
   (`name_default`, `name_mixed`), and a struct with its own `write_to` writes
   no name (`name_write_to`). A parameter is written so:
   - a type has the name it has two types deep in a representation
     ([functions](../functions/README.md)): it names its module, unless it is
     a number, `Bool`, `String`, a list or a tuple. A struct of the program
     says its file, `Box[main.P]`, also when that file is the main one, and a
     file of a package its path, `pk.sub.P` (`name_struct_arg`, `name_nested`,
     `name_containers`, `name_phantom*`, `pf_*`);
   - an integer is followed by its type, `3 : SIMD[DType.int, 1]`, and a
     `Bool` is not (`name_int*`, `name_bool`);
   - a floating-point number has 17 significant digits as `Float64`, 9 as
     `Float32`, 5 as `Float16` and 4 as `BFloat16`, without the zeros at the
     end. It has an exponent when more than three zeros would have to fill up
     the places: `1000`, but `1.0E+4`, and `0.001`, but `1.0E-4`
     (`name_float*`);
   - a text ends in the character of code zero, followed by its number of
     bytes: `{"hi\0", 2 : SIMD[DType.int, 1]}` (`name_string`);
   - a value of a struct is its fields in braces, in the order of their
     declarations, and that of a tuple has braces twice (`name_struct_value*`,
     `name_tuple_value`). The elements of a list cannot be written
     (`name_list_value`).
8. **Generic code copies where plain code moves.** Generic code, of a function or
   of a struct, is settled once for all types. So a variable or a field of `self`
   whose type is a type parameter, `Z` or `Self.Z`, or a member of one, `X.E`,
   does not move at its last use (rule 3 of [transfers](../transfers/README.md)): it
   is copied and dies then, as a bit copy does. That holds for a variable, an
   assignment, an argument of a `var` parameter, an element of a literal, a
   `return` and an `out` result (`gc_var`, `gc_assign`, `gc_pass_var`, `gc_list`,
   `gc_return*`, `gc_out_result`, `gc_self_field`, `gc_member`). A copy that
   nothing reads is made too (`gc_var`, `gc_chain`). The type may be
   `ImplicitlyCopyable` by its bound or by a claim (`gc_claim`, `gc_ctif`). `^`
   moves (`gc_transfer`). What counts is the type as the code declares it: a value
   of `W[Z]`, or of a plain type in a function with parameters, moves as
   elsewhere (`gc_wrapped`, `gc_self_whole`, `gc_ctparam_value`, `gc_shadow`).
   In the same way a value whose type is a type parameter lies in memory for a `ref` name, also where
   the type is `Int` (`gr_ref_*`).
9. **An error in the brackets comes first.** In `P[…](…)`, with one initializer or
   several, a name in the brackets that `P` lacks is `unexpectedKeyword`, a value too many
   `arityMismatch`, a type where a value stands `typeMismatch`, and a variable
   `valueAsType`, before any error of the arguments (`be_k1` to `be_k10`). A bad length of a vector in
   a field is reported where `P` is instantiated, with no class (`be_dup2`). A parameter
   of the type `SIMDLength` prints as its number, `Wave[DType.float32, 2]` (`be_n1`).

## Probes

`random_N` are random programs with the generic structs `Box[T]` and
`Pair[T, U]`, generic functions over them, and constants of a struct type.
`name_*` and `pf_*` print names, in one file and in several. `gc_*` copy values
in generic code, and their `*_plain` do the same without parameters. `arg_*` write
types of the library, and names that nothing declares, in the brackets. The
others are named for what they show.

## Status

As in [comptime](../comptime/README.md#status). This folder holds 261 probes. `i_ufcs_wrong` calls a method on the bare
name of a generic struct with a value of another struct, `Box.get(O(3))`, where
the model gives another class.
