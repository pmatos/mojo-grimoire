import MojoGrimoire.Core.Vector

/-!
What the instructions that `llvm_intrinsic` names do, as code in the language
itself (#1947).

An intrinsic sees only the bits of its arguments: how wide the lanes are and
how many, but not whether they have a sign. So the text of each works on lanes
of `UInt8` to `UInt256`, and makes the lanes of the result from them. Those on
floating-point numbers are functions of `std.math` or built from them. One that
is not here is outside the subset (`tests/sweep/instructions/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The type of the result of an intrinsic: one vector or number, or a pack
of two, `_RegisterPackType[A, B]`. -/
inductive IntrinsicResult where
  | one (v : VectorTy)
  | pack (a b : VectorTy)
  deriving DecidableEq

/-- The width of the lanes of `v`, when they are integers. -/
def laneWidth? (v : VectorTy) : Option Nat :=
  match v.lane with
  | .int k => some k.width
  | _ => none

/-- The name of the intrinsic `name` without `llvm.` and without the types
that may end it, as in `llvm.ctpop.v4i32`. An intrinsic of one processor has
none. -/
def intrinsicBase (name : String) : String :=
  let isType (s : String) : Bool :=
    let s := if s.startsWith "v" then ((s.drop 1).dropWhile Char.isDigit).toString else s
    (s.startsWith "i" || s.startsWith "f") && s.length > 1 && (s.drop 1).all Char.isDigit
  let parts := (name.splitOn ".").drop 1
  if parts.head? == some "x86" then ".".intercalate parts
  else ".".intercalate (parts.filter fun s => !isType s)

/-- The lines that set `r` to what the intrinsic `base` gives for one lane,
from the lanes `x`, `y` and `z` of its arguments, unsigned numbers of `w`
bits, with the number of the arguments and whether a `Bool` that says what is
undefined follows them. -/
def laneSource (base : String) (w : Nat) : Option (Nat × Bool × List String) :=
  let top := w - 1
  let signed (x : String) := s!"Int{w}({x})"
  match base with
  | "ctpop" => some (1, false, ["var r = x - x", "while x != 0:", "    x &= x - 1", "    r += 1"])
  | "ctlz" => some (1, true, [s!"var r = UInt{w}({w})", "while x != 0:", "    x >>= 1", "    r -= 1"])
  | "cttz" => some (1, true, ["var r = x - x", s!"while r < {w} and (x >> r) & 1 == 0:", "    r += 1"])
  | "bitreverse" => some (1, false,
      ["var r = x - x", s!"for _ in range({w}):", "    r = (r << 1) | (x & 1)", "    x >>= 1"])
  | "bswap" => if w == 8 then none else some (1, false,
      ["var r = x - x", s!"for _ in range({w / 8}):", "    r = (r << 8) | (x & 255)", "    x >>= 8"])
  | "abs" => some (1, true, ["var r = x", s!"if {signed "x"} < 0:", "    r = 0 - x"])
  | "fshl" => some (3, false,
      [s!"z %= {w}", "var r = x", "if z != 0:", s!"    r = (x << z) | (y >> ({w} - z))"])
  | "fshr" => some (3, false,
      [s!"z %= {w}", "var r = y", "if z != 0:", s!"    r = (x << ({w} - z)) | (y >> z)"])
  | "uadd.sat" => some (2, false, ["var r = x + y", "if r < x:", "    r = ~(x - x)"])
  | "usub.sat" => some (2, false, ["var r = x - y", "if x < y:", "    r = x - x"])
  | "sadd.sat" => some (2, false, ["var r = x + y", s!"if ((x ^ r) & (y ^ r)) >> {top} != 0:",
      s!"    r = (x >> {top}) + (~(x - x) >> 1)"])
  | "ssub.sat" => some (2, false, ["var r = x - y", s!"if ((x ^ y) & (x ^ r)) >> {top} != 0:",
      s!"    r = (x >> {top}) + (~(x - x) >> 1)"])
  | "umax" => some (2, false, ["var r = x", "if x < y:", "    r = y"])
  | "umin" => some (2, false, ["var r = x", "if y < x:", "    r = y"])
  | "smax" => some (2, false, ["var r = x", s!"if {signed "x"} < {signed "y"}:", "    r = y"])
  | "smin" => some (2, false, ["var r = x", s!"if {signed "y"} < {signed "x"}:", "    r = y"])
  | _ => none

/-- The lines that set `r` to what the intrinsic `base` gives for one lane, from
the floating-point lanes `x`, `y` and `z` of its arguments, with the number of
these. `minnum` and `maxnum` pass over a NaN, which `minimum` and `maximum`
give; these two take `-0.0` for less than `0.0`. -/
def floatLaneSource (base : String) : Option (Nat × List String) :=
  let whole (f : String) := some (1, [s!"var r = {f}(x)"])
  -- The other argument where the first is a NaN or `test` holds.
  let pick (test : String) := some (2, ["var r = x", s!"if x != x or {test}:", "    r = y"])
  let ordered (test zero : String) := some (2, ["var r = x", "if x != x or y != y:", "    r = x + y",
    s!"elif {test} or (x == 0 and y == 0 and copysign(x - x + 1, {zero}) < 0):", "    r = y"])
  match base with
  | "floor" | "ceil" | "trunc" | "sqrt" => whole base
  | "fabs" => whole "abs"
  | "roundeven" | "rint" | "nearbyint" => whole "round"
  | "round" => some (1, ["var r = trunc(x)", "if abs(x - r) >= 0.5:", "    r += copysign(r - r + 1, x)"])
  | "copysign" => some (2, ["var r = copysign(x, y)"])
  | "fma" | "fmuladd" => some (3, ["var r = x.fma(y, z)"])
  | "minnum" => pick "y < x"
  | "maxnum" => pick "y > x"
  | "minimum" => ordered "y < x" "y"
  | "maximum" => ordered "y > x" "x"
  | _ => none

/-- The functions of the library that the lines of `floatLaneSource` call. -/
def laneFunctions : List Name := ["floor", "ceil", "trunc", "sqrt", "copysign"]

/-- The names `xs` that a program imports, with those that its instructions need
(`laneFunctions`). -/
def importedByLanes (xs : List Name) : List Name :=
  xs ++ if xs.contains "llvm_intrinsic" then laneFunctions.filter (!xs.contains ·) else []

/-- The lines that set `r` to the result of the arithmetic `base` on the
unsigned numbers `x` and `y` of `w` bits, and `lost` to whether it does not
fit. -/
def overflowSource (base : String) (w : Nat) : Option (List String) :=
  let top := w - 1
  match base with
  | "uadd.with.overflow" => some ["var r = x + y", "var lost = r < x"]
  | "usub.with.overflow" => some ["var r = x - y", "var lost = x < y"]
  | "umul.with.overflow" => some ["var r = x * y", "var lost = x != 0 and r // x != y"]
  | "sadd.with.overflow" => some ["var r = x + y", s!"var lost = ((x ^ r) & (y ^ r)) >> {top} != 0"]
  | "ssub.with.overflow" => some ["var r = x - y", s!"var lost = ((x ^ y) & (x ^ r)) >> {top} != 0"]
  | "smul.with.overflow" => some ["var r = x * y",
      s!"var lost = (~x == 0 and y == 1 << {top}) or (x != 0 and ~x != 0 and Int{w}(r) // Int{w}(x) != Int{w}(y))"]
  | _ => none

/-- The method of a vector of unsigned lanes, or of signed ones when the
second part holds, that gives what the reduction `base` does. -/
def reduction? (base : String) : Option (Name × Bool) :=
  [("add", "reduce_add", false), ("mul", "reduce_mul", false), ("and", "reduce_and", false),
    ("or", "reduce_or", false), ("umax", "reduce_max", false), ("umin", "reduce_min", false),
    ("smax", "reduce_max", true), ("smin", "reduce_min", true)].lookup
      ((base.dropPrefix? "vector.reduce.").elim "" (·.toString))

/-- The value of `ResultType` that is a pack of `a` and `b`. No program
builds one. -/
def packSource (a b : String) : String := s!"return ResultType(_first={a}, _second={b})"

/-- The lines of the intrinsics that only an x86-64 processor has, by their
names, for arguments of the types `args` and the result `res`. -/
def x86Source (name : String) (args : List VectorTy) (res : IntrinsicResult) : Option (List String) :=
  let widths := args.map fun v => (laneWidth? v, v.length)
  let carry (w : Nat) (lines : List String) : Option (List String) :=
    match res with
    | .pack c r =>
      if widths == [(some 8, 1), (some w, 1), (some w, 1)] && laneWidth? c == some 8 && c.length == 1 &&
          laneWidth? r == some w && r.length == 1 then
        some ([s!"var x = UInt{w}(a1)", s!"var y = UInt{w}(a2)"] ++ lines ++
          [packSource s!"{c.lane.name}(1 if carry else 0)" s!"{r.lane.name}(r)"])
      else none
    | _ => none
  let add := ["var r = x + y", "var carry = r < x", "if a0 != 0:", "    r += 1", "    carry = carry or r == 0"]
  let sub := ["var r = x - y", "var carry = x < y", "if a0 != 0:", "    carry = carry or r == 0", "    r -= 1"]
  let mask (lane : NumTy → Bool) (n : Nat) (bits : String) (top : Nat) : Option (List String) :=
    match args, res with
    | [v], .one r =>
      if lane v.lane && v.length == n && laneWidth? r == some 32 && r.length == 1 then
        some [s!"var bits = {bits}", "var r = UInt32(0)", s!"for i in range({n}):",
          s!"    r |= UInt32(bits[i] >> {top}) << UInt32(i)", "return ResultType(r)"]
      else none
    | _, _ => none
  match name with
  | "x86.addcarry.64" => carry 64 add
  | "x86.addcarry.32" => carry 32 add
  | "x86.subborrow.64" => carry 64 sub
  | "x86.subborrow.32" => carry 32 sub
  | "x86.sse.movmsk.ps" => mask (· == .float .float32) 4 "a0.to_bits()" 31
  | "x86.sse2.movmsk.pd" => mask (· == .float .float64) 2 "a0.to_bits()" 63
  | "x86.sse2.pmovmskb.128" => mask (fun t => t matches .int _ && numberWidth t == 8) 16 "a0.cast[DType.uint8]()" 7
  | "x86.sse2.pmadd.wd" =>
    match res with
    | .one r => if widths == [(some 16, 8), (some 16, 8)] && laneWidth? r == some 32 && r.length == 4 then
        some ["var x = a0.cast[DType.int16]().cast[DType.int32]()", "var y = a1.cast[DType.int16]().cast[DType.int32]()",
          "var r = ResultType(0)", "for i in range(4):",
          s!"    r[i] = {r.lane.name}(x[2 * i] * y[2 * i] + x[2 * i + 1] * y[2 * i + 1])", "return r"]
      else none
    | _ => none
  | _ => none
where
  /-- The number of bits of the integer type `t`. -/
  numberWidth : NumTy → Nat
    | .int k => k.width
    | _ => 0

/-- The lines of the body of `llvm_intrinsic[name, R](a0, …)`, whose arguments
have the types `args` and whose result is `res`, when the intrinsic is one
that the model has and takes these. -/
def intrinsicSource (name : String) (args : List VectorTy) (res : IntrinsicResult) : Option (List String) := do
  let base := intrinsicBase name
  if base.startsWith "x86." then return ← x86Source base args res
  let first ← args.head?
  if base == "expect" then
    guard (args == [first, first] && res == .one first)
    return ["return a0"]
  let names := ["x", "y", "z"]
  if first.lane matches .float _ then
    let (n, lines) ← floatLaneSource base
    guard (args == List.replicate n first && res == .one first)
    return eachLane first.length (fun at_ => (names.take n).zipIdx.map fun (x, k) => s!"var {x} = a{k}{at_}") lines "r"
  if first == ⟨.bool, 1⟩ && args.all (· == first) && res == .one first then
    -- A number of one bit.
    return ← match base, args.length with
      | "ctpop", 1 | "bitreverse", 1 => some ["return a0"]
      | "umax", 2 => some ["return a0 or a1"]
      | "umin", 2 => some ["return a0 and a1"]
      | _, _ => none
  let w ← laneWidth? first
  let same (v : VectorTy) : Bool := laneWidth? v == some w && v.length == first.length
  let lanes (n : Nat) (at_ : String) : List String :=
    (names.take n).zipIdx.map fun (x, k) => s!"var {x} = UInt{w}(a{k}{at_})"
  if let some lines := overflowSource base w then
    let .pack r lost := res | none
    guard (args.length == 2 && args.all same && same r && lost == ⟨.bool, r.length⟩)
    if r.length == 1 then return lanes 2 "" ++ lines ++ [packSource s!"{r.lane.name}(r)" "lost"]
    return ["var all = a0", s!"var each = SIMD[DType.bool, {r.length}](fill=False)", s!"for i in range({r.length}):"] ++
      (lanes 2 "[i]" ++ lines ++ [s!"all[i] = {first.lane.name}(r)", "each[i] = lost"]).map ("    " ++ ·) ++
      [packSource (if r == first then "all" else s!"all.cast[DType.{r.lane.name.toLower}]()") "each"]
  if let some (m, signed) := reduction? base then
    guard (args.length == 1 && first.length != 1 && res matches .one ⟨_, 1⟩)
    let .one r := res | none
    guard (laneWidth? r == some w)
    return [s!"return ResultType(a0.cast[DType.{if signed then "" else "u"}int{w}]().{m}())"]
  let (n, flag, lines) ← laneSource base w
  let .one r := res | none
  guard (same r && (args.take n).all same && args.length == n + (if flag then 1 else 0))
  guard (!flag || args.getLast? == some ⟨.bool, 1⟩)
  pure (eachLane first.length (lanes n) lines s!"{r.lane.name}(r)")
where
  /-- The lines that give what `lines` do for each of `n` lanes: `lanes` sets
  their names, from the text of the index of a lane, and `made` is the lane
  of the result. -/
  eachLane (n : Nat) (lanes : String → List String) (lines : List String) (made : String) : List String :=
    if n == 1 then lanes "" ++ lines ++ ["return ResultType(r)"] else
    ["var all = ResultType(0)", s!"for i in range({n}):"] ++
      (lanes "[i]" ++ lines ++ [s!"all[i] = {made}"]).map ("    " ++ ·) ++ ["return all"]

end MojoGrimoire.Parse
