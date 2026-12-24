# Feature: which types of the library meet which traits of the library

A feature of the rule loop (#1333)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
type parameter bounded by a trait of the library, such as `T: Defaultable` or
`T: Intable`, whose type argument is a type of the library, such as `Int`,
`Optional[Int]` or `StaticString`, and what the body may then do with a `T`.
Bounds of the program's own traits are in [traits](../traits/README.md), and
conformances that hold only for some types in
[conditional-conformance](../conditional-conformance/README.md).

In one sentence: a type of the library meets a fixed list of traits, some of
them only when its elements do, and in the body `T()`, `Int(x)`, `Bool(x)`
and the like do what the same text does with the type written out.

## Rule

1. **The traits of each type** (`at_*`, `by_*`, `bn_*`). A dash means never;
   "elements" means when every element type meets the trait. All of them are
   `AnyType`, `Movable` and `Deinitable`.

   | type | `Copyable` | implicitly | `Equatable` | `Comparable` | `Hashable` | `Writable` | `Defaultable` | `Boolable` | `Sized` | `Iterable` |
   | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
   | numbers | yes | yes | yes | yes | yes | yes | yes | yes | yes, 1 | - |
   | `String` | yes | yes | yes | yes | yes | yes | yes | yes | - | - |
   | `StaticString` | yes | yes | yes | - | yes | yes | yes | yes | - | - |
   | `Error` | yes | yes | - | - | - | yes | - | - | - | - |
   | `NoneType` | yes | yes | - | - | - | yes | yes | - | - | - |
   | `List` | elements | - | elements | - | elements | elements | yes | yes | yes | yes |
   | `Array` | elements | - | elements | elements | elements | elements | elements | - | yes | yes |
   | `Tuple` | elements | elements | elements | elements | elements | elements | elements | - | yes | - |
   | `Optional` | elements | elements | elements | - | elements | elements | yes | yes | - | yes |
   | `Dict` | elements | - | elements | - | elements | elements | yes | yes | yes | yes |

   Numbers are also `Intable`, `Absable` and `Roundable`; `Bool` is `Intable`
   and `Floatable`, but not `Absable` (`bn_absable_bool`). Numbers are
   `Indexer`. `String` and `StaticString` are `IntableRaising` and
   `FloatableRaising`. What is `Iterable` is `IterableOwned` too, and what is
   `Equatable` and `Hashable` is a `KeyElement` (`by_owned`, `by_raising`,
   `by_keys`). Numbers, `Bool`, `StaticString` and `NoneType` are
   `RegisterPassable`, and so are a tuple and an Optional of such types, but
   no array; of these the tuple and the Optional are not
   `TrivialRegisterPassable` (`by_register`, `bn_register_*`). No other type of the table is
   `Intable` (`bn_intable_*`). `NoneType` as a type is `Writable`, but the
   literal `None` passed to a `T: Writable` does not give `T` a type
   (`be_none`); `NoneType()` does (`bv_none`).
2. **Traits that follow from others** (`bk_*`). `Comparable` gives
   `Equatable`, `Copyable` gives `Movable`, `ImplicitlyCopyable` gives
   `Copyable`. `KeyElement` is only another name for
   `Equatable & Hashable & Movable`: a struct that names these three meets it
   (`bk_names`), and it does not give `Copyable` (`bk_key_copy`). A type
   parameter meets what its own bound gives (`bk_forward`,
   `bk_forward_not`).
3. **What a body may do.** `T()` needs `Defaultable`, `Int(x)` and
   `x.__int__()` need `Intable`, `Bool(x)`, `if x`, `while x`, `not x` and
   `x.__bool__()` need `Boolable`, `len(x)` needs `Sized`, `abs(x)`
   `Absable` and `round(x)` `Roundable`. Without the bound the body is
   rejected, called or not (`bd_no_bound_unused`):

   | written without its bound | error |
   | --- | --- |
   | `T()` with `Movable`, not `Copyable` | `arityMismatch` (`bd_no_bound`) |
   | `T()` with `Copyable` or without `Movable` | `noMatchingInit` (`bd_copyable`, `bd_trait`) |
   | `Int(x)`, `Bool(x)`, `T(3)` | `noMatchingInit` (`bi_no_bound`, `bb_no_bound`, `bd_with_argument`) |
   | `if x` | `missingMethod` (`bb_if_no_bound`) |

   `T()` then has the initializers that `T`'s bounds give it, also through
   a trait (`bd_trait_movable`, `bd_iterator`): the one that moves a value,
   whose argument is missing, that one and the one that copies, or none.

   `Indexer` does not allow `Int(x)` (`bi_indexer`), nor `Intable` `Bool(x)`
   (`bi_bool_of`). `Float64(x)` of a `T: Intable` passes the check of the body
   and fails in each instance, `violatedConstraint` (`bi_float`).
4. **What it then does** is what the type itself does: `T()` is `0`, `0.0`,
   `False`, empty text, an empty list or dictionary, an Optional without a
   value, a tuple or an array of such values (`bd_*`), and `Int(x)` cuts a
   `Float64` towards zero (`bi_f64`). For a struct each runs its method, once
   (`bi_struct`, `bb_struct`, `bs_abs_struct`). `Array[E, n]()` makes its
   elements in order, and has no constructor when `E` is not `Defaultable`
   (`bv_array_own`, `bv_array_unfit`).
5. **A type argument that lacks a trait** is `typeMismatch` at the call,
   written in brackets or found from an argument (`bn_*`, `bb_err`,
   `bi_optv`).
6. **What a struct must have** (`br_*`). `Boolable`, `Intable`, `Absable`,
   `Roundable`, `Sized`, `Indexer` and `Comparable` require their method, with
   the result that the trait names and without `raises`; else
   `traitConformance`. `Hashable`, `Equatable` and `Writable` give theirs from
   the fields.
7. **The initializer that `Defaultable` gives** (`di_*`, `br_defaultable`).
   A struct that conforms to `Defaultable` and declares no initializer without
   parameters gets one, beside those it declares. It makes the fields in their
   order, each as `T()` of its type does. An initializer whose parameters all
   have default values fits `S()` as well, which is then ambiguous, but `T()`
   in a generic body runs the derived one (`br_default_values`). A struct with
   a field whose type is not `Defaultable` still conforms, and only `S()` is an
   error, `violatedConstraint`.

## Status

The model agrees on all of these but the probes in
[behind.json](behind.json): methods of numbers called by their names
(`bm_int`, `bm_bool`, `bi_method`, `bb_method`; #1331), the type `NoneType`
for the literal `None` (`bd_none`, `bv_none`), `DType` (`at_dt`, `be_dt`;
#1813), `Indexer` (`br_indexer`), two methods `__round__` in one struct
(`bs_round_struct`), an assignment to a `mut` parameter whose type is not
`Deinitable` (`bd_reset_kept`), a `Dict` as a key (`by_dict_key`; #1770),
`RegisterPassable` of texts, tuples and Optionals (`by_register_static`,
`by_register_parts`), an `Error` as a field (`di_error_field`), and `T()` in a
generic body where the derived initializer stands beside one with default
values (`br_default_values`, `di_defaults_generic`).
