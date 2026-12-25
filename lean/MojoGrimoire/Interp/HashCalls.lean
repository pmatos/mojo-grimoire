import MojoGrimoire.Core.Hash
import MojoGrimoire.Core.Vector
import MojoGrimoire.Core.VectorHash
import MojoGrimoire.Interp.Value
import MojoGrimoire.Check.HashCalls

/-!
What the calls that hash a value give (#1770, `MojoGrimoire.Check.hashSig`).
The state of a hasher is a word (`MojoGrimoire.Core.Hasher`), which its
struct holds as the `Int` with the same bits.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The word with the bits of the `Int` `n`. -/
def wordOf (n : Int) : UInt64 := .ofInt n

/-- The `Int` with the bits of the word `w`. -/
def ofWord (w : UInt64) : Int := w.toInt64.toInt

/-- The value `v`, with an integer literal as the `Int` that it becomes. -/
def settledInt : Value → Value
  | .intLit n => .int n
  | v => v

/-- The value of the call `f` on the state of a hasher, of the arguments
`args`. -/
def hashResult (f : Name) (args : List Value) : Option Value :=
  match f, args.map settledInt with
  | "$hashStart", [] => some (.int (ofWord Hasher.startWord))
  | "$hashDone", [.int s] => some (.int (ofWord (Hasher.mk (wordOf s)).finish))
  | _, _ => none

/-- The bytes that the values `es` are, if each is a number. -/
def byteArray? (es : List Value) : Option ByteArray := do
  let bytes ← es.mapM fun
    | .num n => n.toInt?
    | .int n | .intLit n => some n
    | _ => none
  pure ⟨(bytes.map (·.toNat.toUInt8)).toArray⟩

/-- The hasher `h` once it has taken the value `v`. The zeros of a floating-point
type are one unless the number is `raw`, passed to `_update_with_simd` itself. -/
def hashInto (h : Value) (raw : Bool) (v : Value) : Option Value := do
  let .struct s [(f, .int n)] := h | none
  let state := Hasher.mk (wordOf n)
  let state ← match v with
    | .bool b => some (state.bool b)
    | .string x => some (state.text x)
    | .int n | .intLit n => some (state.number (.ofInt (.int .int) n))
    | .num x => some (state.number x raw)
    | .list es _ => (byteArray? es.toList).map state.bytes
    | .struct _ [(_, .list es _)] => do
      let xs ← es.toList.mapM Value.number?
      pure (state.lanes ((xs.head?.bind (·.ty.bits?)).getD 1) xs)
    | _ => none
  pure (.struct s [(f, .int (ofWord state.state))])

end MojoGrimoire.Interp
