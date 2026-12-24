# A type parameter inside a type

Point 13 of the rule in [README.md](README.md), #1333. Its probes are `in_*`,
and `gl_*` from compile-time code (#1814).

The type of a parameter may hold `T`: `List[T]`, `Array[T, 2]`,
`Tuple[T, Int]`, `Optional[T]`, a function type `def(T) thin -> Int`, and any of these in another
(`in_*`). The argument's type is matched part by part, and `T` is what
stands in its place: `Int` for a `List[Int]` passed to a `List[T]`
(`in_list_var`), the element type of the inner lists for a
`List[List[T]]` (`in_list_nested_param`). It may be a list or any other
type of a value: `f(xs)` of a `List[Int]` where `f` takes a `T` gives
`T` the type `List[Int]` (`in_list_whole`, `in_whole_explicit`), which
meets the bounds that such a list meets (`in_whole_unmet`).
- The first argument whose parameter holds `T` gives it, in the order of
  the parameters, and the others must fit that type
  (`in_list_two_first`, `in_list_two_second`), after a conversion if
  there is one (`in_list_two_convert`).
- An argument whose type has another shape does not convert:
  `typeMismatch`, also when `T` stays unknown (`in_list_from_int`,
  `in_list_from_array`, `in_wrong_then_unbound`). The length of an array
  is compared after `T` is found (`in_array_length`). Only when every
  argument fits, and no parameter holds `T`, is the call
  `arityMismatch` (`in_unrelated`).
- A list literal has no type of its own there. Its elements give
  `T` (`in_list_literal`), and an empty one gives none: it is
  `typeMismatch` if it comes before the argument that gives `T`
  (`in_literal_empty_after`), and takes the type after it
  (`in_literal_empty_before`).
- An `Optional[T]` takes a plain value, which gives `T`
  (`in_optional_value`), and `None`, which makes `T` the type of `None`
  (`in_optional_none`, `in_optional_and_value`).
- In the body, a list, an array, a tuple or an `Optional` of a `T` can
  be destroyed only if a `T` can (rule 5 of the README): a variable, a
  parameter `var xs: List[T]` or a temporary that would be is
  `missingExplicitDestruction` when the bound lacks `Deinitable`
  (`in_kept_*`, `in_list_owned`). So is an element replaced in the list
  (`in_kept_append`). `clear` and `or_else`, which destroy a `T`, are
  then refused at the call (`in_kept_clear`, `in_optional_or_else`).

## Status

The model is behind on

- an empty literal before the argument that gives `T`;
- a temporary or an element of a type without `Deinitable` that is
  destroyed;
- an overload that is not generic beside one that is (`in_list_overload`);
- the error of `in_unrelated_wrong`.
