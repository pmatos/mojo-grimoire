# D-0027 in detail: overflow in local byte powers

[The D-0027 ruling](decision-log.md#d-0027-overflow-in-local-byte-powers-provisional)
concerns local powers that saturate only at `-O0`. It keeps the
distinct results of the powers that saturate in every build.

## Summary

- Date: 2026-12-16
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Program: [below](#programs), checked as source by
  [source guards](../../lean/MojoGrimoireTest/Parse/FloatRulings.lean). No suite
  program, since the result depends on the build. The [numerical guards](../../lean/MojoGrimoireTest/Core/FloatPowerRulings.lean)
  check the four formats and the direct and widened controls.
- Compiler: the fourth power of the maximum and the reciprocal of
  positive zero give the maximum at `-O0` and NaN or infinity at the
  default level.
- Model: direct integer powers agree with the explicit products and
  division. The loop controls and the local seventeenth power saturate.
  A program's power is one or the other by what the compiler knows of its
  operands, which the model does not follow: a power of run-time values on
  which the two calculations differ is outside the subset (exit 3) when it
  is evaluated, and any other has their common result.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1028#issuecomment-7761128911)
  on 2026-12-16 (#1028), provisional.
- Decision and rationale: use the results of repeated multiplication
  and a final reciprocal for the disputed powers, as in the
  [explicit arithmetic](#evidence) at every setting.
- Upstream report: [draft](compiler-bugs/d0027.json) awaiting human filing.

## Programs

```mojo
def main():
    var x = Float8_e4m3fn(448)
    print(x ** 4, Float8_e4m3fn(0) ** -1)
```

The control computes both results explicitly too, then repeats the
operations on elements of a list.

```mojo
def main():
    var x = Float8_e4m3fn(448)
    var z = Float8_e4m3fn(0)
    print(x ** 4, (x * x) * (x * x), z ** -1, 1.0 / z)
    var xs = [x, z]
    for i in range(len(xs)):
        var y = xs[i]
        print(y ** 4, (y * y) * (y * y), y ** -1, 1.0 / y)
```

The next program compares smaller and larger exponents on the same
local values.

```mojo
def main():
    var x = Float8_e4m3fn(448)
    var z = Float8_e4m3fn(0)
    print(x ** 2, x ** 3, x ** 4, x ** 5, x ** -1, x ** -2, z ** -1, z ** -2)
    print(x ** 17, x ** -17, z ** -17)
```

For each of the other formats, replace the type throughout and
substitute that format's maximum for `448`.

## Compiler

The 2026-12-16 runs used Linux x86-64 and `mojo build` at the default
level, at each of `-O0`, `-O1`, `-O2` and `-O3`, and with `-D ASSERT=all`.
All built and ran. Here is the full output of the first program.

| Type | Maximum | `-O0` | All other builds |
| --- | ---: | --- | --- |
| `Float8_e4m3fn` | 448 | `448.0 448.0` | `nan nan` |
| `Float8_e4m3fnuz` | 240 | `240.0 240.0` | `nan nan` |
| `Float8_e5m2` | 57344 | `57344.0 57344.0` | `inf inf` |
| `Float8_e5m2fnuz` | 57344 | `57344.0 57344.0` | `nan nan` |

For the first format, the control prints the following at `-O0`.

```text
448.0 nan 448.0 nan
448.0 448.0 0.001953125 0.001953125
0.0 0.0 448.0 448.0
```

All other builds give `nan nan nan nan` on the first line and the same
two loop lines. For every format the explicit local operations give
the last column of the table at every setting. The fourth power of the
list's maximum and the reciprocal of its positive zero always saturate.

For the third program, `x ** 2` and `x ** 3` give the same NaN or
infinity as the explicit local products, at every setting. The fifth
power follows the fourth. Raising positive zero to `-2` gives the same
result as its reciprocal. Raising the maximum to `-2` at `-O0` gives its
reciprocal. The other settings give the reciprocal of the overflowing
square, zero for `Float8_e5m2` and NaN for the other three formats.

The local seventeenth power consistently saturates to the maximum,
so its reciprocal is the reciprocal of the maximum at every setting.
For example, with `Float8_e4m3fn`, the last line always reads
`448.0 0.001953125 448.0`.

## Evidence

The [integer exponent calculation](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/simd.mojo#L4108-L4137)
in the [nearest public source](../decisions/semantics.md#the-reference)
multiplies at the precision of the base. A negative exponent takes the
reciprocal after the positive power has rounded. Two explicit squarings
and the explicit reciprocal therefore give controls for the disputed
powers. Only `Float8_e5m2` among these four formats represents infinity.

The model's default `ScalarFloat.powInt` gives the same NaN or infinity
as those local operations. The widened calculation rounds via `Float32`
and converts back with saturation at each step. That gives the observed
list results and the stable seventeenth power. The ruling preserves
those results. It makes no general decision about other byte operations.
