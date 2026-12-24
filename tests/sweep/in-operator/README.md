# Feature: the operators `in` and `not in`

A feature of the rule loop (#1770)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
beside [dict](../dict/README.md) and [set](../set/README.md).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop).

1. **Meaning.** `a in b` is the call `b.__contains__(a)`, and `a not in b`
   is `not` of it. The expression has the type that the method returns, so
   it need not be a `Bool` (`in_struct_nobool`, `in_ret_owner`), but
   `not in` then needs a truth value (`in_struct_nobool_not`).
   - `a` is evaluated first, then `b`, by the operand-order rule, and both
     are borrowed: a place is read after the calls beside it
     (`in_evalorder_*`, `in_changes`, `in_changes_left`). What was made
     for the operator dies after it (`in_owner_list`, `in_owner_dict`).
   - A method that raises, that takes its operand as `var`, or that
     changes `self` works as in any call (`in_struct_raises`,
     `in_var_param`, `in_mut_self`; `immutablePlace` on a value,
     `in_mut_self_rv`).
2. **What has it.** A list, an array and a tuple compare each element with
   `==` (`in_list`, `in_array`, `in_tuple`); a string looks for a part of
   itself (`in_str`, `in_strlit`); a dictionary looks for a key
   (`in_owner_dict`) and a set for an element. A number is looked in as a
   vector of one lane: `3 in 5` is `False` (`in_int`).
   - A struct that declares `__contains__` has it (`in_struct`); with a
     parameter more or fewer the declaration is `arityMismatch`
     (`in_two_params`).
   - Anything else is `missingMethod`: a range, an `Optional` and
     the keys, values and items of a dictionary (`in_range`, `in_opt`,
     `in_values`, `in_struct_iter_only`).
   - The left side converts to the type of the elements as an argument
     does: `typeMismatch` when it cannot (`in_wrong_list`),
     `violatedConstraint` for a float literal in a list of integers
     (`in_float_in_ints`), and for elements without `==` (`in_noeq`).
3. **Precedence.** `in` stands with the comparisons: looser than `+` and
   `|`, tighter than `not` and `and` (`in_prec_*`, `in_neg`).
   - It chains with them: `1 < 2 in xs` is `1 < 2 and 2 in xs`, with the
     middle evaluated once (`in_chain2`, `in_chain_calls`). The middle is
     copied, so a list held in a variable there is `implicitCopy`
     (`in_chain_places`). `not in` can be only the first comparison of a chain
     (`in_chain_notin_first`); later it is a syntax error
     (`small_forms_prose_chain_notin*` in `tests/parse/`).
   - A line inside parentheses can start with it (`in_paren_newline`).

## Probes

`T` and `K` print when they are made, copied and destroyed. `in_*` are the
operator by itself; `oo_*` combine it with calls that change its operands,
`er_*` ask which of two errors comes first, and `kt_*` look strings up.

## Status

The model has both operators, also in chains. `behind.json` lists every probe
here on which it is behind.
