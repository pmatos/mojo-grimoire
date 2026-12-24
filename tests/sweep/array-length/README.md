# Feature: the length of an array, `a.length`

A feature of the rule loop (#1332)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
member `length` of an `Array[T, n]` and of its type. The rest of an array is in
[literal](../literal/README.md) and in the folders of the features that use one.

In one sentence: `a.length` is the `n` of the type of `a`, a constant that
reads nothing of `a`.

## Rule

1. **It is `n`, as an `Int`** (`al_var`, `al_type`, `al_field`, `al_nested`,
   `al_generic`), and no literal: it does not convert to a `Float64` or a
   `UInt8` (`al_float`, `al_int_type`).
2. **It does not read `a`.** `a` may have no value yet (`al_uninit`) or no
   longer (`al_moved`), and it dies as if the text did not name it
   (`al_last_use`). What stands on the way to the array still runs: the call in
   `f().length` (`al_call`) and the index in `xs[i()].length`
   (`al_index_effect`).
3. **It is known at compile time**, through a type or through an argument:
   in a constant (`al_comptime`), a `comptime if` (`al_comptime_if`), a
   `comptime for` (`al_comptime_for`) and a type (`al_bound`).
4. **It is no place**: an assignment to it and a `mut` argument are
   `immutablePlace` (`al_assign`, `al_mut`).
5. No other type of the library with elements has it: a list and a tuple are
   `unknownAttribute` (`al_list`, `al_tuple_no`), and so is `a.size`
   (`al_size`).

## Probes

`arrays` holds whole programs, `al_*`.

## Status

The model agrees on all of these but those in [behind.json](behind.json): a
result type that names an argument, `Array[Int, a.length]` (`al_bound`), and
the class of the error of a call `a.length()` (`al_call_method`).
