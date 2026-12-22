# D-0030 in detail: direct conversions to BFloat16

[The D-0030 ruling](decision-log.md#d-0030-direct-conversions-to-bfloat16-provisional)
rounds a finite floating-point operand once to `BFloat16`. Passing it
as an argument or computing it in a loop does not change the result.
A stored `Float32` intermediate contributes its already rounded value.

## Summary

- Date: 2026-12-16
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Program: [A Float64 parameter](#a-float64-parameter), checked as source
  by [source guards](../../lean/MojoGrimoireTest/Parse/FloatRulings.lean). No suite
  program, since the result depends on the build.
- Compiler: the first program printed `1.0078125` by default and `1.0`
  at `-O0`. Some `Float32` subnormals lost their entire magnitude.
- Model: `ScalarFloat.cast` with destination `.bfloat16` rounds once
  and preserves signed subnormal results.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7763587479)
  on 2026-12-16 (#1028), provisional.
- Decision and rationale: use the direct rounding of [local variables](#a-local-variable)
  and optimized parameters, including for [subnormals](#float32-subnormals).
  The [numerical guards](../../lean/MojoGrimoireTest/Core/FloatConversionRulings.lean)
  check this and the contrasting results of `runtimeBFloat16`.
- Upstream report: [draft](compiler-bugs/d0030.json) awaiting human filing.

## A Float64 parameter

```mojo
def show(x: Float64):
    print(BFloat16(x))

def main():
    show(1.0039062500000002)
```

The default build, `-O1`, `-O2`, `-O3` and `-D ASSERT=all` printed
`1.0078125`. The `-O0` build printed `1.0`. The stored input is exactly
one `Float64` step above the midpoint `1.00390625` between these two
results. At `Float32` precision the same input lands on the midpoint,
where rounding to even selects `1.0`.

### A stored intermediate

```mojo
def show(x: Float64):
    var y = Float32(x)
    print(x, y, BFloat16(x), BFloat16(y), BFloat16(-x), BFloat16(-y))

def main():
    show(1.0039062500000002)
    show(1.00390625)
    show(1.0117187499999998)
    show(1.01171875)
```

The magnitudes below use the full values of the midpoints. Negating
the inputs changed only the signs of the outputs. The direct column
holds at the five settings other than `-O0`. Direct conversion at
`-O0` gave the last column, as did conversion of the stored `y` in
all six builds.

| `x` | Exact value of `y` | Direct | From `y` |
| --- | --- | --- | --- |
| 1.0039062500000002 | 1.00390625 | 1.0078125 | 1.0 |
| 1.00390625 | 1.00390625 | 1.0 | 1.0 |
| 1.0117187499999998 | 1.01171875 | 1.0078125 | 1.015625 |
| 1.01171875 | 1.01171875 | 1.015625 | 1.015625 |

This second midpoint has the even neighbour above it. Here the
input one step below the midpoint is the one that changes result.

### A local variable

```mojo
def main():
    var x: Float64 = 1.0039062500000002
    var y = Float32(x)
    print(BFloat16(x), BFloat16(Float32(x)), BFloat16(y))
    print(BFloat16(-x), BFloat16(Float32(-x)), BFloat16(-y))
```

All six builds gave the following two lines. The nested conversion
here agreed with the direct one. Reading the stored `y` gave the even
neighbour at the midpoint.

```text
1.0078125 1.0078125 1.0
-1.0078125 -1.0078125 -1.0
```

As a further control, each of the four positive inputs in the table
and the two outer neighbours `1.0039062499999998` and
`1.0117187500000002` was tested locally. A direct cast and the
positive nested expression gave the direct result at all settings.
For the two outer neighbours this gave `1.0` and `1.015625`.
Converting from the stored intermediate always gave the even neighbour.

### A loop

```mojo
def main():
    for i in range(1, 4):
        var x: Float64 = Float64(i) * 1.0039062500000002
        print(x, BFloat16(x), BFloat16(-x), BFloat16(Float32(x)), BFloat16(Float32(-x)))
```

Every build printed the same three lines. Both direct conversions,
of `x` and `-x`, matched the nested conversions in this loop.

```text
1.0039062500000002 1.0 -1.0 1.0 -1.0
2.0078125000000004 2.0 -2.0 2.0 -2.0
3.011718750000001 3.015625 -3.015625 3.015625 -3.015625
```

The specified direct magnitudes are `1.0078125`, `2.015625` and
`3.015625`. The first two inputs sit just above midpoints, while
the third gives the same answer either way.

## Float32 subnormals

```mojo
def show(x: Float32):
    print(x, BFloat16(x), BFloat16(-x))

def main():
    show(2.890493e-39)
    show(5.780987e-39)
    show(8.67148e-39)
```

At `-O0` each pair of conversions printed `0.0 -0.0`. The other five
builds gave these lines, also obtained in all six builds by putting
the inputs in local `Float32` variables in `main`.

```text
2.890493e-39 2.8469e-39 -2.8469e-39
5.780987e-39 5.785636e-39 -5.785636e-39
8.67148e-39 8.632537e-39 -8.632537e-39
```

```mojo
def main():
    for i in range(1, 4):
        var x: Float32 = Float32(i) * 2.890493e-39
        print(x, BFloat16(x), BFloat16(-x), BFloat16(Float64(x)), BFloat16(Float64(-x)))
```

Here all six builds gave `0.0 -0.0 0.0 -0.0` after the same printed
inputs. The positive operands have bits `0x1f7985`, `0x3ef30a` and
`0x5e6c8f`. At a spacing of $2^{-133}$, the nearest `BFloat16`
magnitudes are 31, 63 and 94 units. These are the nonzero results
above, with the original sign for each negative input.

## Scope

The exact input values, the local controls and the agreement across
the optimized parameter calls support direct rounding to nearest
with ties to even. This ruling concerns finite floating-point inputs
to a direct cast. It leaves NaN encodings, integer conversions,
the [power ruling](decision-log-d0028.md) and the [open arithmetic
questions](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7763679400) separate.
