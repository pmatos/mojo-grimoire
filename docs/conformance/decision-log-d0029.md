# D-0029 in detail: decimal literals in the exponent-only format

[The D-0029 ruling](decision-log.md#d-0029-decimal-literals-in-the-exponent-only-format-provisional)
selects the conversion through `Float32` when a decimal literal supplies a
`Float8_e8m0fnu` value. Even an exact power of two changes exponent across
builds when supplied directly.

## Summary

- Date: 2026-12-16
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Program: [below](#programs), checked as source by
  [source guards](../../lean/MojoGrimoireTest/Parse/FloatRulings.lean). No suite
  program, since the result depends on the build. The [numerical guards](../../lean/MojoGrimoireTest/Core/FloatSpecial.lean)
  check the conversion and the printed exponents.
- Compiler: the first program printed `2**65` in the default build and
  `2**1` at `-O0`.
- Model: `SpecialFloat.ofDecimal` gives the exponent zero for `1.0`.
  The value prints as `2**0` and widens to `1.0`.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7763587479)
  on 2026-12-16 (#1028), provisional.
- Decision and rationale: round the literal to `Float32` first, then
  convert its magnitude to the exponent-only format. This agrees with
  the [explicit conversions](#evidence) across all builds.
- Upstream report: none needed, since a later nightly fixes it; the human
  dropped [the draft](compiler-bugs/d0029.json) on 2026-12-22.

## Programs

The first two programs supply the same literal by a constructor and
by an annotated assignment. The third makes the intermediate value
explicit and also prints the widened result.

```mojo
def main():
    var x = Float8_e8m0fnu(1.0)
    print(x)
```

```mojo
def main():
    var x: Float8_e8m0fnu = 1.0
    print(x)
```

```mojo
def main():
    var x = Float8_e8m0fnu(Float32(1.0))
    print(x, Float32(x))
```

## Compiler

The 2026-12-16 runs used Linux x86-64. All three programs built and ran
with `mojo build` at each setting.

| Setting | Constructor | Assignment | Explicit conversion |
| --- | --- | --- | --- |
| Default | `2**65` | `2**1` | `2**0 1.0` |
| `-O0` | `2**1` | `2**65` | `2**0 1.0` |
| `-O1` | `2**65` | `2**-63` | `2**0 1.0` |
| `-O2` | `2**65` | `2**1` | `2**0 1.0` |
| `-O3` | `2**65` | `2**1` | `2**0 1.0` |
| `-D ASSERT=all` | `2**1` | `2**-63` | `2**0 1.0` |

The exponent also depends on the name of the source file (2026-12-17). The
constructor printed `2**1` in the default build and `2**-127` at `-O0` when
it was saved as `program.mojo`, and `2**65` at both when saved as `a.mojo`.

## Evidence

In the [nearest public source](../decisions/semantics.md#the-reference)
a [literal](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L1122-L1138)
has its own conversion. A [stored value](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L2551-L2554)
converts through `Float32`. The library describes [rounding upward](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L4158-L4164)
and [decoding the exponent](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L4187-L4212).
For `Float32(1.0)`, the biased exponent is 127 and the fraction is zero.
The target stores 127, so the power has exponent zero.

The following controls used both `Float8_e8m0fnu(Float32(x))` and
`Float8_e8m0fnu(Float64(x))`, with each decimal written in place of
`x`. Both conversions printed the indicated exponents and widened
to the corresponding powers of two in all six builds.

| Inputs | Printed exponents, in order |
| --- | --- |
| `0.125`, `0.25`, `0.5`, `1.0`, `2.0`, `4.0`, `8.0`, `16.0` | -3, -2, -1, 0, 1, 2, 3, 4 |
| `0.1`, `0.375`, `0.75`, `1.5`, `2.75`, `4.125`, `8.875`, `1000.0` | -3, -1, 0, 1, 2, 3, 4, 10 |
| `1.0000001`, `2.0000002`, `0.99999997`, `3.9999999`, `12.5`, `12.1`, `1.25`, `128.0` | 1, 2, 0, 2, 4, 4, 1, 7 |

Those inputs do not distinguish the two paths. The decimal
`1.0000000596046448` exceeds the midpoint between `1.0` and the next
`Float32`. Direct rounding to `Float32` therefore gives a value above
one, and the ruled conversion gives `2**1`. Storing that decimal in
`Float64` first gives exactly the midpoint. Narrowing to `Float32`
then rounds to one and gives `2**0`. The two explicit conversions
printed these different exponents for both signs in all six builds.
The numerical guards keep these paths distinct. The ruling leaves
integer literals and stored number conversions unchanged.
