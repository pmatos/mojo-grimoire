import MojoGrimoire.Core.Hash

/-!
The hash of a vector (#1813), whose lanes a hasher takes two at a time
(`tests/sweep/vector-functions/README.md`).
-/

namespace MojoGrimoire.Core.Hasher

/-- The encoding of a number in memory, in which both zeros of a
floating-point type are the positive one. -/
def encoding (x : Number) : Nat :=
  match x with
  | .int x => x.bits.toNat
  | .bool b => b.toNat
  | .float x => if x.value == .negativeZero then 0 else x.bits.toNat
  | .special x => if x.value == .negativeZero then 0 else x.bits.toNat
  | .literal _ => 0

/-- Take the lanes `xs` of a vector, numbers of `width` bits: two lanes at a time
are two words, without extending a sign, and each wider lane is taken as a
number of its type. -/
def lanes (h : Hasher) (width : Nat) : List Number → Hasher
  | x :: y :: rest =>
    let h := if width ≤ 64 then h.twoWords (.ofNat (encoding x)) (.ofNat (encoding y))
      else (h.scalar width (encoding x)).scalar width (encoding y)
    h.lanes width rest
  | _ => h

end MojoGrimoire.Core.Hasher
