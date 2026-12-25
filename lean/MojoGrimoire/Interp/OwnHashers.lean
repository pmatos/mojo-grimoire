import MojoGrimoire.Interp.HashCalls
import MojoGrimoire.Interp.String
import MojoGrimoire.Interp.View

/-!
How a value is taken into a hasher that the program declares (#2056).

What takes a value into a hasher does not know which hasher it is: a `Hashable` type
says only which of its parts it gives, in order. The type of the hasher then has the
three methods of `Hasher`. A number and a `Bool` go to its `_update_with_simd`, a text
to its `update` as its bytes, and `finish` gives the hash. A number of a
floating-point type that is hashed is given as the unsigned integer of its bits, with
one zero for both; one that a program passes to `_update_with_simd` itself stays what
it is.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The function that calls the hidden method `m` of the hasher `h` of the struct
`s`, with a value of the type `t`. -/
def takingCall (s m : Name) (t : Ty) : FunDecl :=
  ⟨"$taking", [⟨.mutable, "h", .struct s⟩, ⟨.read, "value", t⟩], .noneType,
    [.expr (.call (methodCallee s m) [.place (.var "h"), .place (.var "value")])], none, false⟩

/-- The function that gives the hash of what the hasher `h` of the struct `s` has
taken. -/
def hashCallOf (s : Name) : FunDecl :=
  ⟨"$hashOf", [⟨.read, "h", .struct s⟩], .num (.int .uint64),
    [.ret (some (.call (methodCallee s takeHash) [.place (.var "h")]))], none, false⟩

/-- The number that a hasher is given for the number `x`: `x` itself, or the bits of
one of a floating-point type, for which both zeros are the positive one. -/
def hashedNumber (x : Number) : Number :=
  let bits (width : Nat) (n : Nat) : Number :=
    match IntKind.all.find? fun k => !k.signed && k.width == width && k != .uint with
    | some k => .ofInt (.int k) n
    | none => x
  match x.settled with
  | .float x => bits x.format.width (if x.value == .negativeZero then 0 else x.bits.toNat)
  | .special x => bits x.format.width (if x.value == .negativeZero then 0 else x.bits.toNat)
  | x => x

/-- Gives the value `v` to the hasher at `h`, of the struct `s` of the program: a
number as it is if it is `raw`. That of a vector is outside the subset (#1813). -/
def giveHasher (call : GetterCall) (h : Ref) (s : Name) (raw : Bool) (v : Value) : EvalM Unit := do
  let give (m : Name) (t : Ty) (v : Value) : EvalM Unit :=
    discard (call (takingCall s m t) [.arg (.place h), .arg (.value v)] [] [] [])
  let number (x : Number) : EvalM Unit :=
    let x := if raw then x else hashedNumber x
    give (takeNumber x.ty) (.num x.ty) (.num x)
  match v with
  | .struct _ [(_, .list ..)] => throw (.outside "a vector given to a hasher of the program")
  | .bool b => number (.bool b)
  | .int n | .intLit n => give (takeNumber (.int .int)) .int (.int n)
  | .num x => number x
  | .string text =>
    let cell ← alloc (.string text)
    give takeBytes byteSpan (.view cell 0 text.utf8ByteSize)
    discard (take cell)
  | .list es p =>
    let cell ← alloc (.list es p)
    give takeBytes byteSpan (.view cell 0 es.length)
    discard (take cell)
  | v => give takeBytes byteSpan v

/-- The hash that the hasher `h` of the struct `s` of the program gives, whose value
is `v`: its method runs on the place itself, if `h` has one. -/
def givenHash (call : GetterCall) (h : Arg) (s : Name) (v : Value) : EvalM Value := do
  let run (r : Ref) : EvalM Value := do
    match ← call (hashCallOf s) [.arg (.place r)] [] [] [] with
    | .value v => pure v
    | _ => stuck "a hash that is no value"
  match h.cell with
  | some r => run r
  | none => do
    let cell ← alloc v
    let given ← run cell
    discard (take cell)
    pure given

end MojoGrimoire.Interp
