# Feature: the choice between overloads

A part of the feature of variadic parameters
([variadics](../variadics/README.md), #1917)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). A
function with `*args` is seldom overloaded without a question about which one
a call takes, so this folder looks for the general rule. It contains the
costs that [iterators](../iterators/README.md) (#1825) found for `var` and
read parameters, and adds generic, `ref`, variadic and defaulted ones.

## Rule

This rule explains the recorded result of every probe in this folder. Of the
candidates that can take the call, compare these in order. The first that
differs decides, the lower one wins, and candidates equal in all of them make
the call `ambiguousCall`.

1. The number of implicit conversions. A literal of a number or a text counts
   half of one for the type that it has where none is expected, which decides
   where other arguments convert too
   ([text-overloads](../text-overloads/README.md)).
2. A candidate without a `*` parameter comes before one with it.
3. Among candidates with one, the one whose `*xs` receives at least one
   argument comes before the one whose `*xs` is left empty.
4. The sum of the costs of the arguments, by the table.
5. The number of type and value parameters. A pack `*Ts` counts as two, and
   a `ref` parameter as one more.

| Argument | read | `var` | generic | `ref` | `*xs` |
| --- | --- | --- | --- | --- | --- |
| a place of a struct type or `String` | 0 | 2 | 0 | 0 | 0 |
| an owned value of such a type | 1 | 0 | 1 | 1 | 1 |
| a place of type `Int` | 0 | 3 | 1 | 1 | 1 |
| the `Int` that a call returns | 0 | 0 | 1 | 1 | 1 |
| a literal or constant | 0 | 1 | 1 | 1 | 1 |

A generic, variadic or pack parameter that is `var` costs what `var` costs. A
default that the call uses costs what a constant passed there would, so
`var p: T = T(5)` is dearer than no parameter at all, while a read one is not.

So `f(1)` prefers `f(a: Int)` to `f(*a: Int)`, to a generic one and to one
that converts, and `f(a)` beside `f(a, b=1)` is ambiguous
([defaults](../defaults/README.md)).

## How it was tested

The table was fitted on hand-written programs and on every pair of kinds for
an `Int` or `String` argument (300 choices, `int_*`), then used to predict:

- every pair of 43 signatures of up to three fixed parameters, plain and
  generic, with and without a `*` parameter, called with one to three
  arguments: all 1,018 as predicted (`pair_*`), once a pack was counted as
  two;
- two rounds of 300 random sets of two or three candidates with `var`, read,
  generic, defaulted and variadic parameters: 299 of 300 in each (`rand_*`).
  The two misses had a `var` parameter whose default was used, and gave the
  last sentence below the table.

A sample of each is recorded here. `kinds_*` are pairs of kinds of
parameters for `Int` arguments, and `ov_*` the hand-written ones.

## Part 3 may be a compiler bug

The language reference says the opposite of part 3: "A candidate that passes
no values to a `*args` argument wins"
([overloads](https://mojolang.org/docs/reference/function-overloads/)). By
that sentence `f(1)` takes `f(a: Int, *b: Int)` before `f(*a: Int)`, and the
compiler takes the second (`ov_two_var`, `ov_two_var_b`, some of `pair_*`).
The part holds in all the probes with no exception, so it is stated here as
the compiler has it. Draft:
`docs/conformance/compiler-bugs/issue-1917-empty-variadic.json`. If Modular
calls it a bug, these probes change with the pin.

## Status

Steps 1 to 3 of #1917 are done. The model has no variadic parameters, and
compares costs only for some of the kinds. [behind.json](behind.json) lists
the probes on which it disagrees.
