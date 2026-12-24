# Feature: types with cases that have parameters

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
[enums](../enums/README.md) holds the rule of types with cases. This folder adds
`union B[T: Movable & Deinitable]:` and `enum E[n: Int]:`.

## Rule

1. A `union` or an `enum` takes parameters as a struct does: types and values,
   with defaults and names (`gu_two`, `gu_value`, `ge_dflt`). Its arguments are written, `B[Int].full(3)`, or found from the
   payload, `B.full(3)`, and `B[Int].empty()` needs them written (`gu_infer*`).
2. A pattern may name the case by `.full(x)`, `B.full(x)`, `B[Int].full(x)` or,
   in a method, `Self.full(x)`. The arguments in a pattern are not compared with
   the type of the subject (`gu_pat*`, `gu_methodpat*`).
3. The payload of a case must be `Movable` and `Deinitable`, and the declaration
   is checked once, with what its bounds say of `T`, whether a program uses it or
   not (`gu_nomov`, `gu_nodein`, `gu_noinst`). The type can be copied when it says
   so and every payload can (`gu_copy*`).
4. Methods and traits work as for a struct (`gu_method`, `gu_write`, `gu_eq`,
   `gu_trait`). A printed value names the type with its arguments:
   `B[SIMD[DType.int, 1]].full(3)` (`gu_write`, `ge_print`).

## Status

Steps 1 to 4 of the loop are done, and the model follows the rule but for what
`behind.json` lists: a payload that names a parameter without `Self.`, which
the model accepts (`gu_unq`), and empty brackets where every parameter has a
default, `B[].full(3)` (`gu_default`).
