# D-0031 in detail: rounding products in Float32 and Float64 remainders

[D-0031](decision-log.md#d-0031-rounding-products-in-float32-and-float64-remainders-withdrawn)
was ruled a compiler bug, and withdrawn once its cause was known: the
documented [contraction](../decisions/semantics-numbers.md#one-rounding-or-two)
of the product inside `%` with the subtraction that follows it. The model
rounds the product separately for stored `Float32` and `Float64` operands,
so its result does not depend on the other values observed in a loop.

## Summary

- Date: 2026-12-16; withdrawn 2026-12-22
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Program: [The remainder alone](#the-remainder-alone), checked as source
  by [source guards](../../lean/MojoGrimoireTest/Parse/FloatRulings.lean). No suite
  program, since the result depends on the build.
- Compiler: the first remainder was `-5.551115123125783e-17` by default
  and `0.0` at `-O0`. With `--fp-mode contract=off` it is `0.0` at every
  level ([detail](#with-contraction-off)).
- Model: `FloatOp.mod.evalStored?` rounds the product before subtraction
  and gives `0.0`. The [numerical guards](../../lean/MojoGrimoireTest/Core/FloatConversionRulings.lean)
  also check the contrasting results of `fusedMod?`.
- Classification: not a compiler bug, ruled by the human on 2026-12-22. The
  [first ruling](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7763587479),
  a compiler bug, provisional, was of 2026-12-16 (#1028).
- Decision and rationale: use the separate operations of the
  [library definition](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L1363-L1371),
  as in the [explicit arithmetic](#the-rounded-product) and the
  uncontracted builds.
- Upstream report: none.

## With contraction off

On 2026-12-22 the [loop below](#the-remainder-alone), in both types, and a
loop of the opposite signs were built with `--fp-mode contract=off` at the
default level, at `-O0`, `-O1` and `-O2`, and with `-D ASSERT=all`. Every
remainder was `0.0`, as in the model. The results in the rest of this page
are of 2026-12-16, with the default `--fp-mode contract=fast`.

## The remainder alone

```mojo
def main():
    for i in range(1,4):
        var x = Float64(i)
        var y = Float64(0.1)
        print(x % y)
```

The table gives the results of this loop and the same loop with
`Float32` in both places. The default build, `-O1`, `-O2`, `-O3` and
`-D ASSERT=all` agreed on each negative result.

| `x` | `Float64` | `Float32` | Both types at `-O0` |
| --- | --- | --- | --- |
| 1 | -5.551115123125783e-17 | -1.4901161e-08 | 0.0 |
| 2 | -1.1102230246251565e-16 | -2.9802322e-08 | 0.0 |
| 3 | -1.6653345369377348e-16 | -4.4703484e-08 | 0.0 |

With `print((-x) % (-y))` in place of the last line the nonzero
remainders changed sign. The zeros stayed positive. Passing the same
positive arguments to a function gave zero at all six settings in
both formats.

```mojo
def show(x: Float64, y: Float64):
    print(x % y)

def main():
    show(1.0, 0.1)
    show(2.0, 0.1)
    show(3.0, 0.1)
```

## The rounded product

```mojo
def main():
    for i in range(1,4):
        var x = Float64(i)
        var y = Float64(0.1)
        var p = (x // y) * y
        print(x, x % y, (-x) % (-y), p, x - p)
```

All six builds at either precision printed the same results.

```text
1.0 0.0 0.0 1.0 0.0
2.0 0.0 0.0 2.0 0.0
3.0 0.0 0.0 3.0 0.0
```

With just `print(x % y, p)` as the last line the product still printed
as `x`, but the remainder returned to the values in the first table.
With `print(x % y, x - p)` both printed values followed that table.
Observing a named product alone does not ensure separate rounding of
every use.

For these inputs the rounded quotient is the integer $10x$.
Floor and truncation agree here. In `Float64` the stored tenth is
$3602879701896397/2^{55}$, so the exact product is $x+x/2^{54}$.
In `Float32` the stored tenth is $13421773/2^{27}$ and the product
is $x+x/2^{26}$. Rounding either product to the operand type gives
back $x$. Keeping the product exact until subtraction accounts for
the negative residuals.

## Opposite signs and nonzero remainders

The [library at the nearest public revision](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L1363-L1371)
uses the quotient truncated toward zero. It subtracts the product
and adds the divisor when exactly one operand is below zero and the
difference is nonzero. An incorrect nonzero difference can therefore
change the result by nearly a full divisor.

```mojo
def main():
    for i in range(1, 8):
        var x = Float64(i) * Float64(1.0)
        var y = -Float64(0.1)
        var q = Int(x / y)
        var p = Float64(q) * y
        var d = x - p
        var answer = d
        if (x < 0) != (y < 0) and d != 0:
            answer += y
        print(x, y, q, p, d, x % y, answer)
```

The first line in every build except `-O0` was

```text
1.0 -0.1 -10 1.0 0.0 -0.10000000000000006 0.0
```

At `-O0` the last two values were both `0.0`. The explicit answer was
zero in every build. The difference in the `%` column persists here
even with all the intermediate values printed.

The checks covered both formats, all four sign pairs, the seven
dividend magnitudes above and both this program and a version
printing only `x % y`. All 112 cases gave zero at `-O0`. The 560
results from the other five builds matched the fused subtraction
and sign adjustment.
For the same signs that left a small residual. For opposite signs it
triggered the extra addition.

As a control, the [loop that prints the product](#the-rounded-product)
with divisor `0.375` gave `0.25`, `0.125` and `0.0` for `x % y` at both
precisions and all settings. Further loops used dividend
magnitudes `i * 0.1875`, divisors of magnitude `0.25` or `0.7` and the
same sign pairs and two print forms. All 1,344 results matched the
separate arithmetic. For example, `0.75 % -0.7` gave `-0.65` in
`Float32` and `-0.6499999999999999` in `Float64`.

The decision covers only `Float32` and `Float64` remainder. The
[BFloat16 remainder question](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7764006687)
remains open.
