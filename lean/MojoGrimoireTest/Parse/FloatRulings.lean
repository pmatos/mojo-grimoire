import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
The source programs of the rulings D-0026 to D-0031 (#1028). The compiler's
result of each changes with the build settings, so none is a program of the
suite: with contraction for D-0026 and D-0031, which are no bugs. The model gives the ruled result, or stops where
it cannot tell which of the compiler's two calculations applies.
-/

namespace MojoGrimoireTest.Parse.FloatRulings

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

private def ran (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate ls)).toOption.map (run · 100000)

private def prints (ls : List String) (out : List String) : Bool :=
  ran ls == some (.finished out)

-- D-0026. The power of an element and of the literal agree.
#guard prints ["def main():", "    var xs = [Float64(2.610895914032238), Float64(1.0)]",
  "    for i in range(len(xs)):", "        print(xs[i] ** 0.5)"] ["1.6158266967816315", "1.0"]

-- D-0027. The powers of a byte format overflow on a local and saturate on
-- a parameter. A run-time power on which the two calculations differ is
-- outside the subset, and any other has their common result.
private def bytePower (base : String) (n : Int) : Option Outcome :=
  ran ["def main():", s!"    var x = Float8_e4m3fn({base})", s!"    print(x ** {n})"]
#guard [("448", 4), ("448", 17), ("0", -1), ("0", -2)].all fun (x, n) =>
  (bytePower x n).any (· matches .outside ..)
#guard bytePower "-1.5" 3 == some (.finished ["-3.5"])
#guard bytePower "2" (-1) == some (.finished ["0.5"])

-- D-0028. A power keeps a subnormal value and its sign.
#guard prints ["def main():", "    var x = BFloat16(5.877471754111438e-39)",
  "    print(x ** 1, x ** -1, x * 1.0, 1.0 / x)"]
  ["5.877472e-39 1.7014118e+38 5.877472e-39 1.7014118e+38"]
#guard prints ["def main():", "    var xs = [BFloat16(-5.877471754111438e-39), BFloat16(1.0)]",
  "    for i in range(len(xs)):", "        print(xs[i] ** 0.5)"] ["nan", "1.0"]

-- D-0029. A decimal literal converts through `Float32`.
#guard prints ["def main():", "    var x = Float8_e8m0fnu(1.0)", "    print(x)"] ["2**0"]

-- D-0030. A conversion rounds its operand once, and a stored `Float32`
-- supplies its rounded value.
#guard prints ["def show(x: Float64):", "    print(BFloat16(x), BFloat16(Float32(x)))",
  "def main():", "    show(1.0039062500000002)"] ["1.0078125 1.0"]
#guard prints ["def main():", "    for i in range(1,4):",
  "        var x: Float32 = Float32(i) * 2.890493e-39", "        print(BFloat16(x), BFloat16(-x))"]
  ["2.8469e-39 -2.8469e-39", "5.785636e-39 -5.785636e-39", "8.632537e-39 -8.632537e-39"]

-- D-0031. A remainder rounds the product before the subtraction.
#guard prints ["def main():", "    for i in range(1,4):", "        var x = Float64(i)",
  "        var y = Float64(0.1)", "        print(x % y)"] ["0.0", "0.0", "0.0"]

end MojoGrimoireTest.Parse.FloatRulings
