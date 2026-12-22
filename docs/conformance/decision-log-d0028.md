# D-0028 in detail: subnormal values in BFloat16 powers

[The D-0028 ruling](decision-log.md#d-0028-subnormal-values-in-bfloat16-powers-provisional)
preserves representable subnormals in powers, including the sign test
that decides whether a fractional power gives NaN.

## Summary

- Date: 2026-12-16
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: [below](#programs), checked as source by
  [source guards](../../lean/MojoGrimoireTest/Parse/FloatRulings.lean). No suite
  program, since the results depend on the build. The [numerical guards](../../lean/MojoGrimoireTest/Core/FloatPowerRulings.lean)
  check signed powers, the direct arithmetic and the comparison.
- Compiler: a power at `-O0` can turn a subnormal value into zero.
  The square root of a negative subnormal in a loop can give infinity.
- Model: the default integer and floating powers keep the finite values
  of the first powers and reciprocals. The negative root gives NaN.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7761128911)
  on 2026-12-16 (#1028), provisional.
- Decision and rationale: preserve the value and sign. The [explicit
  local products and quotients](#compiler) retain the values, and
  [testing the sign](#evidence) gives the expected NaN.
- Upstream report: [draft](compiler-bugs/d0028.json) awaiting human filing.

## Programs

The first decimal input rounds to the subnormal `2^-127`, bits
`0x0040`. The second rounds to its reciprocal `2^127`, bits `0x7f00`.

```mojo
def main():
    var x = BFloat16(5.877471754111438e-39)
    print(x ** 1, x ** -1, x * 1.0, 1.0 / x)
```

```mojo
def main():
    var x = BFloat16(1.7014118346046923e38)
    print(x ** -1, 1.0 / x)
```

These two variants also check the opposite signs and integral
floating exponents.

```mojo
def main():
    var x = BFloat16(-5.877471754111438e-39)
    var y = BFloat16(-1.7014118346046923e38)
    print(x ** 1, x ** -1, x * 1.0, 1.0 / x)
    print(y ** -1, 1.0 / y)
```

```mojo
def main():
    var x = BFloat16(5.877471754111438e-39)
    var y = BFloat16(1.7014118346046923e38)
    print(x ** 1.0, x ** -1.0, x * 1.0, 1.0 / x)
    print(y ** -1.0, 1.0 / y)
```

For the sign test, compare the square root on its own with the same
power printed alongside the comparison.

```mojo
def main():
    var xs = [BFloat16(-5.877471754111438e-39), BFloat16(1.0)]
    for i in range(len(xs)):
        print(xs[i] ** 0.5)
```

```mojo
def main():
    var xs = [BFloat16(-5.877471754111438e-39), BFloat16(1.0)]
    for i in range(len(xs)):
        var x = xs[i]
        print(x < 0, x ** 0.5)
```

## Compiler

The 2026-12-16 runs used Linux x86-64 and `mojo build` at the default
level, at each of `-O0`, `-O1`, `-O2` and `-O3`, and with `-D ASSERT=all`.
All built and ran.

| Program | `-O0` | All other builds |
| --- | --- | --- |
| First local input | `0.0 inf 5.877472e-39 1.7014118e+38` | `5.877472e-39 1.7014118e+38 5.877472e-39 1.7014118e+38` |
| Reciprocal of the second input | `0.0 5.877472e-39` | `5.877472e-39 5.877472e-39` |
| First square root | `inf` | `nan` |
| First comparison and square root | `True nan` | `True nan` |

Both loops give `1.0` for the second root. The negative local inputs
give the negatives of the first two rows, including `-0.0` and `-inf`
at `-O0`. With floating exponents `1.0` and `-1.0`, the positive inputs
give the first two rows except at `-O1`. There the two lines are

```text
5.877472e-39 inf 5.877472e-39 1.7014118e+38
0.0 5.877472e-39
```

The following loop varies the integer exponent too.

```mojo
def main():
    var xs = [BFloat16(5.877471754111438e-39), BFloat16(-5.877471754111438e-39), BFloat16(1.0)]
    for i in range(len(xs)):
        var x = xs[i]
        for j in range(-1, 2):
            print(x, j, x ** j)
```

For the positive subnormal, exponents `-1`, `0` and `1` give `inf`,
`1.0` and `0.0` at `-O0` and `-O1`. They give `1.7014118e+38`, `1.0`
and `5.877472e-39` in the other builds. For the negative input the
first and third results change sign. The base one always gives one.

## Evidence

In the [nearest public source](../decisions/semantics.md#the-reference)
the [integer calculation](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L4108-L4137)
starts at one, multiplies by the base for exponent one and takes
a reciprocal for minus one. Both results are exactly representable.
The explicit product and division on the local values confirm this at
every setting. The [floating exponent calculation](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L4063-L4089)
uses the same operations for integral exponents of this size.

For a fractional exponent, the negative-base test precedes the
logarithm. The explicit test on the negative subnormal gives `True`
in every build. Treating the input as signed zero in that comparison
would let the calculation continue and give infinity. Keeping the
stored sign and magnitude gives NaN. The ruling concerns disputed
powers. It leaves questions about general conversions to `BFloat16`
and other arithmetic separate.
