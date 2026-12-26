# Feature: random numbers

A part of the feature *logging, random numbers, paths and temporary files*
(#2048) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)); see
[logging](../logger/README.md) for the other parts. Every name here is in
`std.random` and must be imported (`rn_noimp_a`).

A program that calls `seed(1)` prints the same numbers in every run and on
every machine, so the rule says which numbers they are.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **The block function.** `B(k, c)` is Philox4x32 with ten rounds (Salmon,
   Moraes, Dror and Shaw, *Parallel random numbers: as easy as 1, 2, 3*,
   2011). The key `k` is a `UInt64`, whose low half is the first key word. The
   counter `c` is a number of 128 bits, lowest word first. The result is four
   words of 32 bits.
2. **`Random[rounds=10](*, seed=0x3D30F19CD101, subsequence=0, offset=0)`** is
   a generator with key `seed` and counter `subsequence * 2**64 + offset`
   (`ro_raw`, `rf_philox_mod`). `rounds` below 1 counts as 1 (`rj_rounds`,
   `rk_rounds_one`).
   - `step()` gives `B(k, c)` as a vector of four `UInt32` and adds 1 to the
     counter, which carries into the subsequence (`rj_generator_many`,
     `rk_generator_wrap`).
   - `step_uniform()` turns each word `w` of one step into a `Float32`: the
     low 31 bits of `w`, rounded to `Float32`, times `2**-31 - 2**-55`,
     rounded again. `step_uniform_unbiased()` gives
     `Float32(w) * 2**-32 + 2**-33`, with one rounding of the sum
     (`rn_uniform`, `rj_generator_many`).
   - The three arguments have names only (`rf_gen_pos`) and are `UInt64`: a
     literal converts, a negative one modulo `2**64` (`rf_gen_neg`), an `Int`
     does not (`rf_gen_seedint`).
   - The steps change the generator, so it must be a variable (`rn_raw`,
     `rf_gen_let`). It is copied with `copy()` only (`rf_gen_copy`,
     `rf_gen_implicit`) and works at compile time (`rf_comptime`,
     `rf_comptime_uni`).
3. **`NormalRandom`** has the same arguments and copies the same way
   (`rs_normal_copy`). All its numbers are `Float32`s, and each operation below
   rounds.
   - `step_normal(mean=0, stddev=1)` takes two steps of `step_uniform`, `a`
     and `b`, and gives eight numbers. With `u = 1 - a[i]`, `v = 1 - b[i]`,
     `r = sqrt(-2 log(u))` and `t = 2 pi v`, the first four are
     `r cos(t) * stddev + mean` for the four `i`, and the other four are
     `r sin(t) * stddev + mean` (`rj_normal_generator_near`, `rf_gen_nr`,
     `rs_normal`).
   - `step_normal_4(mean=0, stddev=1)` takes one step of words `w`, in two
     pairs. For `i` = 0 and 2, `u` is `w[i] * 2**-32 + 2**-33` and `t` is
     `w[i + 1] * (2 pi * 2**-32) + 2 pi * 2**-33`, each with one rounding of the
     sum. The numbers `i` and `i + 1` are `r sin(t)` and `r cos(t)`, times
     `stddev` plus `mean` (`rf_gen_nr_mix`, `rs_normal_4`).
   - The sine and the cosine are those of point 9 of
     [math](../math/README.md), whose last digit is known in single precision.
4. **The shared generator.** The functions below draw from one sequence of
   `UInt64`s that belongs to the program. After `seed(a)` it is made of the
   words of `B(a, 0)`, `B(a, 1)` and so on, two words to a number, the first
   one the high half (`ro_seq`, `rn_seeded`). `seed` takes an `Int`, read
   modulo `2**64` (`rn_seed_neg`, `rf_seed_big`), and no `UInt64`
   (`rn_seed_u64`).
   - A program that calls no `seed` starts as if after `seed(0)`
     (`rn_default`). `seed()` starts from the clock (`rn_seed_none`,
     `rh_seedtime`).
   - A `Random` of the program's own does not touch it (`rf_gen_indep`).
   - None of the functions raises (`rj_noraise`) or runs at compile time
     (`rf_comptime_glob`).
5. **`random_ui64(min, max)`, `random_si64(min, max)`** give a number from
   `min` to `max`, both included. If `min >= max` the result is `min` and
   nothing is drawn (`rn_si_swapped`, `ro_eq`). Otherwise let
   `n = max - min + 1`. A draw `v` is thrown away and drawn again while
   `v < 2**64 mod n`, and the result is `min + v mod n` (`ro_rng`, `ro_rng2`,
   `rj_reject`). When `n` is `2**64` the result is `v` (`rj_wide_ends`).
   - The arguments are `UInt64` and `Int64`: an `Int` is `typeMismatch`, and
     so is the result where an `Int` is wanted (`rn_types`, `rf_ui_types`,
     `rn_types2`). They are evaluated before the draw (`rf_order_args`).
6. **`random_float64(min=0, max=1)`** draws one `v`. With
   `u = floor(v / 2**11) * 2**-53` it gives `min + u * (max - min)`, each
   operation rounded (`ro_seq`, `rf_float_args`). So rounding can give `max`
   itself (`rh_edge64`), `max` may be below `min` (`rn_si_swapped`), and it
   draws even if they are equal (`rh_int_eq`). If `max - min` is infinite and
   positive, the result is `(min + u * max) - u * min` (`rk_over*`,
   `rg_float_inf`). On 60 random pairs of bounds all
   results were as predicted.
7. **`randn_float64(mean=0, standard_deviation=1)`** draws twice, `u` and
   `v` as in 6, and gives `mean + sd * sqrt(-2 log(u)) * cos(2 pi v)`
   (`rs_randn_float`). The last digit of the cosine can be
   open, and that of the result with it.
8. **Filling.** `randint`, `rand` and `randn` fill a list, an array, a
   mutable view or `size` elements behind a pointer, from the first element
   on, with one result per element (`rf_rand_array`,
   `rf_randint_span`, `rf_randint_empty`, `rs_pointers`). The type of the
   elements is a parameter, so they work in a function that has it as one
   (`rs_generic`), and for every number type (`rs_types`).
   - `randint(xs, low, high)` draws as in 5, as `Int64`, or as `UInt64` when
     the elements are unsigned, and keeps the low bits of the result
     (`rf_randint`, `rg_randint_i8`, `rg_randint_u64`, `rf_randint_uneg`).
     Floats are `noMatchingInit` (`rf_randint_float`).
   - `rand(xs, *, min=0, max=1, int_scale=None)` with floats draws as in 6. If
     `int_scale` is `s`, a result `x` becomes `floor(x * 2**s) / 2**s`; it is
     then rounded to the type of the element (`rn_fill`, `rf_rand_range`,
     `rf_rand_scale`, `rj_scale`, `rh_scale_edge`, `rf_rand_types`,
     `rh_edge16`, `rh_edge32`). A negative scale is none (`rg_f32scale`).
     With integers, `min` and `max` lose their fraction, a `min` below the
     range of the type becomes its least number and a `max` above the range its
     greatest, and the draw is that of 5, of which the low bits stay (`rk_int_*`).
     So a `min` above the range is the result. The scale is ignored
     (`rg_int_frac`, `rj_int_float_bounds`, `rh_int_scale_ignored`). `Bool` is
     `noMatchingInit` (`rf_rand_bool`).
   - `randn(xs, mean=0, standard_deviation=1)` draws as in 7 and converts, for
     an integer by dropping the fraction (`rj_normal_fill_near`,
     `rf_randn_int`, `rg_f16n`). So the digits of a shorter type are known,
     but for a result next to the middle of two of them.
9. **`shuffle(xs)`** takes a mutable list: for `i` from the last index down to
   1 it draws `j` from 0 to `i` as in 5 and swaps the elements `i` and `j`
   (`ro_shuffle`, `rj_shuffle_many`, `rf_shuffle_two`). The elements must be
   `Copyable`, though they only move (`rg_shuffle_copy`, `rf_shuffle_owned`).
   An array is `typeMismatch` (`rn_shuffle`).

## Predictions

A program of 80 lines (`ran.py`, in the project's files) follows points 1 to
9. On random programs with 1,600 calls of the functions above, 1,600 steps of
`Random` with random keys and counters, and 4,800 integers from random ranges,
every printed number was as predicted, at the default level and at `-O0`.

The numbers of `NormalRandom` were as predicted to the last digit: 32,000 of
`step_normal`, 16,000 with another mean and deviation, and 10,000 of
`step_normal_4`. The last digits of `randn_float64` are open where that of a
cosine is ([math](../math/README.md), point 9): 1,169 of 1,200 were the same as
with the C library, and the others differed in the last digit.

The model follows points 1 to 9. A program that prints a number of
`randn_float64` whose last digit is open is outside it.

The builds here use `--fp-mode contract=off`, as all reference builds do. With
the compiler's default the last digit of 6 can differ, since the product and
the sum are then rounded once.

## Not recorded

| What | Why |
| --- | --- |
| `rand` on integers with a bound outside `Int64`, a negative bound for an unsigned type, or a NaN | the bound is converted to an integer before it is moved into the range, which gives a different number at `-O0` and `-O3`: a likely compiler bug, [issue-2048-rand-bounds.json](../../../docs/conformance/compiler-bugs/issue-2048-rand-bounds.json) |
| `rand` with an `int_scale` of 63 or more | the scale does not fit |
| `randn_float64`, or `randn` on `Float64`, where the last digit of the cosine is open | the C library of the machine gives that digit ([math](../math/README.md), point 9) |
| `from std.random import choice` | rejected with a message that has no class; there is no such function |
