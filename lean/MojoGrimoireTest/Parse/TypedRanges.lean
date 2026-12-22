import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Ranges over the fixed-width integers (#1331) and the floating-point types
(#1028). The probes `r_*` of `tests/sweep/integers/` and
`tests/sweep/floats/` hold the compiler's results. These are the exact
lengths that D-0008 rules, where the compiler's wrap, the results outside
the subset, and the cases that a change of one definition could break
without a probe.
-/

namespace MojoGrimoireTest.Parse.TypedRanges

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of a `main` with the statements `ls`, if it parses. -/
private def main (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate ("def main() raises:" :: ls.map ("    " ++ ·)))).toOption.map
    (run · 100000)

private def prints (ls : List String) (out : List String) : Bool :=
  main ls == some (.finished out)

private def rejects (ls : List String) (e : CheckError) : Bool :=
  main ls == some (.rejected ⟨"main", e⟩)

private def violates (ls : List String) : Bool :=
  (main ls).any (· matches .rejected ⟨_, .violatedConstraint ..⟩)

private def stops (ls : List String) : Bool := (main ls).any (· matches .outside ..)

-- Every name of a range type is its own, and names it back.
#guard rangeNames.length == 3 * (NumTy.all.length + 1)
#guard (rangeNames.map (·.1)).eraseDups.length == rangeNames.length
#guard rangeNames.all fun (s, r) =>
  r.name == s && (rangeType? (.struct s)).any fun q => q.form == r.form && q.elem == r.elem

-- An integer type has the three forms. A float needs a step and more than
-- eight bits.
#guard IntKind.all.all fun k => [RangeForm.zero, .sequential, .strided].all fun f =>
  (RangeType.mk f (.num (.int k))).supported
#guard ((NumTy.all.filter (!·.isInt)).filter fun t => (RangeType.mk .strided (.num t)).supported) ==
  FloatFormat.all.filterMap fun f => if f.width > 8 then some (.float f) else none
#guard NumTy.all.all fun t => t.isInt || !(RangeType.mk .sequential (.num t)).supported

-- The length is the exact count, for the bounds of a whole type too
-- (D-0008).
#guard prints ["var a = Int8(-128)", "var b = Int8(127)",
    "print(len(range(a, b)), len(range(a, b, 1)), len(range(b, a, -1)), len(range(b, a)))"]
  ["255 255 255 0"]
#guard prints ["var a = Int16(-32768)", "print(len(range(a, 32767)), len(range(a, 32767, 1)))"]
  ["65535 65535"]
#guard prints ["var a = Int32(-2147483648)",
    "print(len(range(a, 2147483647)), len(range(a, 2147483647, 1)))"]
  ["4294967295 4294967295"]
#guard prints ["var c = Int128(2) ** 100", "print(len(range(-c, c, Int128(2) ** 90)))"] ["2048"]
#guard prints ["print(len(List[Int8](range(Int8(-128), Int8(127)))))"] ["255"]
#guard stops ["print(len(range(UInt64.MAX)))"]
#guard prints ["for i in range(UInt64.MAX):", "    print(i)", "    break"] ["0"]

-- A field written behind the position counts through the wrap (D-0032).
#guard prints ["var r = range(UInt8(5))", "r.curr = 7", "print(len(r), next(r), r.curr)"]
  ["254 7 8"]

-- A step written to zero repeats, by the bounds that the sign of the type
-- compares.
#guard prints ["var r = range(UInt8(1), UInt8(3), UInt8(1))", "r.step = 0",
  "print(next(r), next(r), len(r))"] ["1 1 0"]

-- The type of the first bound, through every form of an expression.
#guard prints ["var x: UInt8 = 250", "for i in range(x + 3, x + 5):", "    print(i + 10)"]
  ["7", "8"]
#guard prints ["for i in range(-Int8(2), 1):", "    print(i)"] ["-2", "-1", "0"]
#guard prints ["for i in range([UInt8(2)]):", "    print(i - 1)"] ["255", "0"]
#guard rejects ["var n = 4", "for i in range(UInt8(1), n):", "    print(i)"]
  (.noMatchingInit (RangeType.mk .sequential .int).ty)

-- `next`, `iter` and a copy keep the type of the elements.
#guard prints ["var r = iter(range(Int8(127)))", "var s = r", "print(next(r) - 1, next(r), next(s))"]
  ["-1 1 0"]
#guard rejects ["var r = range(Int8(3))", "var x: Int = next(r)", "print(x)"]
  (.typeMismatch .int (.num (.int .int8)))

-- The index of a list's getter converts as that of its subscript does.
#guard prints ["var xs: List[Int] = [10, 20]", "print(xs.__getitem__(UInt8(1)), xs[Int8(0)])"]
  ["20 10"]

private def floats (f : FloatFormat) (a b s : FloatNumber) : FloatRange :=
  ⟨.ofLiteral f a, .ofLiteral f b, .ofLiteral f s⟩

private def tenths (n : Int) : FloatNumber := .finite ((n : Rat) / 10)

-- The count rounds the difference and the quotient, so an element can lie
-- before the end and still be left out: 0.1 + 3 * 0.3 rounds below 1.
#guard (floats .float64 (tenths 1) (tenths 10) (tenths 3)).count? == some 3
#guard (floats .float64 (tenths 0) (tenths 10) (tenths 0)).count? == some 0
#guard (floats .float64 (tenths 50) (tenths 10) (tenths 10)).count? == some 0
#guard (floats .float64 (tenths 0) (.infinity false) (tenths 10)).count? == none
#guard (floats .float64 (tenths 0) .nan (tenths 10)).count? == none

-- The position rounds to a narrow type before the product: 2049 is 2048 in
-- Float16.
#guard (floats .float16 (tenths 0) (tenths 9999) (tenths 5)).element 2049 ==
  (floats .float16 (tenths 0) (tenths 9999) (tenths 5)).element 2048

-- A subscript whose two roundings differ has no single result, but in a
-- type of 16 bits it has.
#guard ((floats .float64 (tenths 1) (tenths 10) (tenths 3)).index? 3).isNone
#guard ((floats .float64 (tenths 0) (tenths 10) (tenths 5)).index? 3).isSome
#guard (List.range 50).all fun i => ((floats .float16 (tenths 1) (tenths 10) (tenths 3)).index? i).isSome

#guard prints ["var r = range(0.1, 1.0, 0.3)", "print(r[0], r[1])"] ["0.1 0.4"]
#guard stops ["var r = range(0.1, 1.0, 0.3)", "print(r[3])"]
#guard stops ["for x in range(0.0, 1e300, 1.0):", "    print(x)", "    break"]
#guard prints ["for x in range(0.0, 1e18, 1.0):", "    print(x)", "    break"] ["0.0"]
#guard violates ["var r = range(1.0)", "print(len(r))"]
#guard violates ["for x in range(0.0, 2.0):", "    print(x)"]
#guard violates ["var r = range(0.0, 1.0, 0.5)", "print(len(List[Float64](r)))"]

end MojoGrimoireTest.Parse.TypedRanges
