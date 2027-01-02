# Feature: masked and strided memory access, and hints

The probes of #2512, steps 1 to 3 of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They cover the functions of `std.sys.intrinsics` that read and write several lanes of memory,
those that only tell the optimizer something, and the options of `prefetch`. Vectors
([simd](../simd/README.md)), pointers ([pointers](../pointers/README.md)) and `prefetch` itself
([system](../system/README.md)) are settled features that the probes combine them with.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was "a loop over the lanes, in order, that skips those which the mask leaves out".
It held for every value. What it did not foresee is which calls fail once they are instantiated.

1. **Loads and stores.** `n` is the number of lanes, `m` the mask, and lane `i` is *on* when `m[i]`.
   Memory is touched only for lanes that are on, so the other addresses may lie past the
   end, in freed memory or nowhere (`l_beyond`, `l_no_read`, `s_huge_mask`, `g_no_address`, `q_freed`).
   - `masked_load[n](p, m, v)` gives `p[i]` for a lane that is on and `v[i]` for another (`l_masked`).
   - `masked_store(x, p, m)` writes `x[i]` to `p[i]` (`t_masked`).
   - `compressed_store(x, p, m)` writes the lanes that are on side by side from `p` on (`c_plain`,
     `c_others`).
   - `strided_load[n](p, s, m)` gives `p[i * s]`, or 0 for a lane that is off, and
     `strided_store(x, p, s, m)` writes there. Every lane is on without a mask. The stride counts
     elements and may be 0 or negative (`s_plain`, `s_mask`, `s_negative`, `r_*`).
   - `gather(a, m, v)` and `scatter(x, a, m)` are like the first two with an address
     `a[i]` for each lane, a vector of `DType.int` that counts bytes (`g_plain`, `a_plain`).
   - **Lanes are written from the first to the last**, so of two at one address the
     last stays (`r_zero`, `a_same`, `a_same_mask`).
2. **What they take.** Every type of numbers that a `Scalar` has fits (`y_*`, `z_*`). A pointer to `Bool` or to
   vectors does not: `typeMismatch` (`y_bool`, `q_vector_memory`), though `gather` reads
   lanes of `DType.bool` at the address of a `Bool` (`z_bool`). What is written needs a pointer that can change it
   (`t_imm_pointer`, `c_imm`, `r_imm`).
   - The number of lanes comes from the mask or from the brackets. `strided_load` needs the brackets when it
     has no mask: `arityMismatch` (`s_infer`, `s_no_width`, `s_from_result`). The other arguments must have as many
     lanes: `typeMismatch` (`l_size_mismatch`, `c_size_wrong`, `r_wrong_width`, `a_size_wrong`).
   - The names are those of the calls `l_kw`, `s_kw`, `t_kw`, `c_kw`, `r_kw`, `g_kw` and `a_kw`. Before the `//` stand
     `dtype`, and `size` too for `gather` and `scatter`, which take no value by place (`g_brackets`).
   - `invariant` and `alignment` change no result, also when the alignment is no power of two
     or negative (`l_align*`, `s_invariant`, `g_align_*`).
3. **What fails once it is instantiated.** A call with one lane never does (`l_align_big`,
   `t_align_zero_scalar`, `t_scalar_mask`). With more lanes:
   - an `alignment` of 0 for `masked_load` or `masked_store` (`l_align_zero`, `t_align_zero`), though not for
     `gather` and `scatter`, where 0 is the default (`a_align_zero`);
   - a value of `masked_store` with another number of lanes than the mask, which its
     signature allows (`t_value_wider*`, `t_value_narrower*`);
   - at compile time **every one of them**, whatever the mask and the stride: `failedEvaluation`
     (`k_masked_load` and the like, `k_const_*`), and only where the computation reaches it (`k_untaken`). One
     lane works there (`k_*_one`).
4. **Hints.** `likely(b)`, `unlikely(b)` and `expect[e](x)` give their argument, also at compile time (`h_values`,
   `x_kinds`, `k_hints`). `assume(b)` does nothing when `b` holds (`u_true`, `k_assume`). When it does not, nothing is
   defined, so no probe does it where it runs.
   - `likely`, `unlikely` and `assume` take a `Bool` or a mask of one lane, and nothing that would have to
     be converted: `typeMismatch` (`h_int`, `h_list`, `h_optional`, `h_scalar`, `h_simd`, `u_int`).
   - `expect` takes a `TrivialRegisterPassable` value, whose type the one in the brackets decides (`x_mismatch*`). It
     must be known: `arityMismatch` without it (`x_none`) and `valueAsType` for a variable (`x_literal_var`).
     Once it is instantiated, the type must be one of whole numbers for the machine: integers, `Bool`, vectors of
     these, `DType` and `None` (`x_vector`, `x_bool_vector`, `x_dtype`, `x_origin_none`). Floating-point numbers and
     structs, also with a single integer, fail (`x_float*`, `x_struct*`, `x_rw`, `x_generic_float`), unless the call is
     only ever computed at compile time (`k_const_float_expect`).
5. **The options of `prefetch`.** `PrefetchRW`, `PrefetchLocality` and `PrefetchCache` each hold a `value`, an
   `Int32`, that can be set (`o_set`). An `Int` makes one, not implicitly, and is cut to 32 bits
   (`o_init`, `o_init_wide`, `o_implicit`). Their constants are `read` 0 and `write` 1; `none` 0, `low` 1,
   `medium` 2 and `high` 3; `instruction` 0 and `data` 1. The same names in capital letters are older
   and deprecated (`o_read`, `o_near`, `o_cache`).
   - Only `PrefetchRW` has an `==`, and it has no `!=` and is not `Equatable` (`o_equal`, `o_not_equal`,
     `o_list_in`, `o_near_equal`, `o_cache_equal`). None has an order, a text, a hash or a conversion (`o_order`,
     `o_print`, `o_repr`, `o_hash`, `o_int`).
   - `PrefetchOptions()` has the fields `rw`, `locality` and `cache`, which are `read`, `high` and `data`. Each method
     gives a copy with one field changed (`o_fields`, `o_fields_set`). No other call makes one (`o_options_init`).
6. **The names.** All are in `std.sys.intrinsics`. `std.sys` has them too, but for the four hints (`n_sys_*`), which
   no message class covers. `likely` and `expect[3]` are values (`v_value*`, `v_given`), and a load whose
   pointer is open is none: `arityMismatch` (`v_value_load`).

Arguments are evaluated in order (`q_order`), and in everything else these are functions like those of a program.

## Likely compiler bug

One, not ruled yet: the signature of `masked_store` accepts a value with more or fewer lanes than the mask, and
the compiler ends with an internal error and no place
([issue-2512-masked-store-lanes](../../../docs/conformance/compiler-bugs/issue-2512-masked-store-lanes.json)).
The model rejects the program too.

## Predictions

The model and the compiler print the same 232 lines for 60 random functions, each with six random calls on a list of 32
numbers, of nine types and 2 to 16 lanes, with random masks, strides and places.

## Probes

`loads`, `stores`, `addresses` and `types` hold point 1 to 3, `compile_time_*` the rest of point 3, `hints_*` point 4,
`prefetches_*` point 5, `names_*` point 6, and `contexts` whole programs; `random_*` are random calls. The model agrees
with all but five, which are gaps of other features (#2501): `SIMD(fill=True)` with no type and no number of lanes
(`c_infer_fill`), three lanes in the default value of a mask (`s_three`), a function with an open origin as a value
(`v_value_load`), `None` in brackets (`x_origin_none`) and a constraint that only compile-time code breaks
(`k_const_float_expect`). Two calls have no probe, since the compiler gives other results at
other optimization levels: `masked_load` with a mask of no lanes and `gather` with three.
