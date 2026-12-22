# D-0026 in detail: rounding products in Float64 powers

[D-0026](decision-log.md#d-0026-rounding-products-in-float64-powers-withdrawn)
was ruled a compiler bug, and withdrawn once its cause was known: the
documented [contraction](../decisions/semantics-numbers.md#one-rounding-or-two)
of two products in the logarithm used for a fractional power with the sums
that follow them. The last bit can change the printed result.

## Summary

- Date: 2026-12-16; withdrawn 2026-12-22
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Program: [below](#programs), checked as source by
  [source guards](../../lean/MojoGrimoireTest/Parse/FloatRulings.lean). No suite
  program, since the result depends on the build. The [numerical guards](../../lean/MojoGrimoireTest/Core/FloatPowerRulings.lean)
  check the stored inputs and the default floating power.
- Compiler: the first result is `1.6158266967816315` at `-O0` and
  `1.6158266967816313` at the default level. With `--fp-mode contract=off`
  it is `1.6158266967816315` at every level
  ([detail](#with-contraction-off)).
- Model: `ScalarFloat.powFloat?` gives `1.6158266967816315`.
- Classification: not a compiler bug, ruled by the human on 2026-12-22. The
  [first ruling](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7761128911),
  a compiler bug, provisional, was of 2026-12-16 (#1028).
- Decision and rationale: round each of the two products before the
  addition that uses it. This agrees with the literal and local
  calculations at every setting and with the separate operations in
  the [logarithm formula](#evidence).
- Upstream report: none.

## Programs

```mojo
def main():
    var xs = [Float64(2.610895914032238), Float64(1.0)]
    for i in range(len(xs)):
        print(xs[i] ** 0.5)
```

The first element rounds to exactly `5879214932769369 / 2^51`, with bits
`0x4004e31d65a03a59`. Both of these controls use the same stored value.

```mojo
def main():
    print(2.610895914032238 ** 0.5)
```

```mojo
def main():
    var x = Float64(20895) / 8003.0
    print(x, x ** 0.5, x ** 1.5)
```

To compare the power and the underlying calculation in one loop, use
the same two list elements.

```mojo
from std.math import exp, log
def main():
    var xs = [Float64(2.610895914032238), Float64(1.0)]
    for i in range(len(xs)):
        var x = xs[i]
        print(x ** 0.5, exp(0.5 * log(x)))
```

## Compiler

The 2026-12-16 runs used Linux x86-64 and `mojo build`, with its default
`--fp-mode contract=fast`, at the default level, at each of `-O0`, `-O1`, `-O2` and `-O3`, and with `-D ASSERT=all`.
All built and ran. The table gives the result for exponent `0.5`.

| Form | `-O0` | All other builds |
| --- | --- | --- |
| First list element | `1.6158266967816315` | `1.6158266967816313` |
| Literal | `1.6158266967816315` | `1.6158266967816315` |
| Local quotient | `1.6158266967816315` | `1.6158266967816315` |
| Power and explicit expression in the loop | both `1.6158266967816315` | both `1.6158266967816313` |

The second element gives `1.0` each time. The local quotient prints as
`2.610895914032238`, and its power with exponent `1.5` is
`4.21875532041137` in every build. Loading the numerator `20895` from
a list instead gives that same power at `-O0` and `4.218755320411369`
at the other settings.

## With contraction off

On 2026-12-22 the first program and the wider check below were built with
`--fp-mode contract=off` at the default level, at `-O0`, `-O1` and `-O2`,
and with `-D ASSERT=all`. All five builds printed the same. The first power
is `1.6158266967816315`, and the 63 powers of the wider check are those of
the `-O0` build without the flag. The model gives the same 63 powers.

## Evidence

The [nearest public source](../decisions/semantics.md#the-reference)
uses an [exponential of the product with the logarithm](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L4063-L4089).
Two products in the double-precision logarithm matter here. The
[polynomial sum](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/math/math.mojo#L6018-L6062)
scales one polynomial by the fourth power of the reduced variable.
The [low correction](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/math/math.mojo#L6138-L6157)
adds the result of another product to a low multiple of the logarithm
of two. The ruling keeps both products separate from the additions.
It leaves the explicit fused multiply-adds in the approximation intact.

For the first input, separate rounding in the numerical calculation
gives a logarithm with bits `0x3feeb5cefc0f4c1a`. Contracting those
products with their additions gives `0x3feeb5cefc0f4c19`. The two
powers have bits `0x3ff9da6d182ae49f` and `0x3ff9da6d182ae49e`
respectively. The latter happens to be closer to the real square root.
Squaring the midpoint of the two results gives the stored base plus
`1913262450071689 / 2^106`. The decision concerns consistent evaluation
of the approximation.

For a wider check, the following program prints the bits of the base,
a separate call to `log` and three powers.

```mojo
from std.memory import bitcast
from std.math import log

def main():
    var xs = [26184, 5760, 22505, 3839, 2587, 25515, 10981, 6818, 6330, 6273, 22467, 19436, 12743, 6227, 11327, 10965, 11843, 11053, 20895, 5522, 19408]
    for i in range(len(xs)):
        var a = Float64(xs[i]) / 8003.0
        print(bitcast[DType.uint64](a), bitcast[DType.uint64](log(a)), bitcast[DType.uint64](a ** 9.5), bitcast[DType.uint64](a ** 0.5), bitcast[DType.uint64](a ** 1.5))
```

The first two columns agree across all builds. Of the 63 powers,
five in the `9.5` column, two in the `0.5` column and five in the
`1.5` column change at `-O0`. In a direct comparison using those base
bits, separate rounding matched all 63 powers at `-O0`, and contracting
the two products matched all 63 at the default level. The two
calculations explain the outputs without identifying a compiler pass.
The ruling applies to powers, leaving separate calls to `log` and
other operations to their own rules.
