import MojoGrimoire.Interp.HashCalls
import MojoGrimoire.Interp.String
import MojoGrimoire.Interp.VectorCalls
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
  let x := x.settled
  let bits (n : Nat) : Number := .ofInt (hashedTy x.ty) n
  match x with
  | .float x => bits (if x.value == .negativeZero then 0 else x.bits.toNat)
  | .special x => bits (if x.value == .negativeZero then 0 else x.bits.toNat)
  | x => x

/-- Gives the value `v` to the hasher at `h`, of the struct `s` of the program: a
number or a vector as it is if it is `raw`. A vector whose type the program does not
name with its number of lanes is outside the subset (`givenVectors`, #1813). -/
def giveHasher (prog : Program) (call : GetterCall) (h : Ref) (s : Name) (raw : Bool) (v : Value) : EvalM Unit := do
  let give (m : Name) (t : Ty) (v : Value) : EvalM Unit :=
    discard (call (takingCall s m t) [.arg (.place h), .arg (.value v)] [] [] [])
  let number (x : Number) : EvalM Unit :=
    let x := if raw then x else hashedNumber x
    give (takeNumber x.ty) (.num x.ty) (.num x)
  match v with
  | .struct _ [(_, .list es _)] => do
    let some xs := es.toList.mapM Value.number? | stuck "a hash of another struct"
    let xs := if raw then xs else xs.map hashedNumber
    let some x := xs.head? | stuck "a vector without lanes"
    let v : VectorTy := ⟨x.ty, xs.length⟩
    if !((findStruct prog s).bind (findMethod · (takeLanes v))).isSome then
      throw (.outside "a vector of a type that is not written out, given to a hasher of the program")
    give (takeLanes v) v.ty (.ofLanes v (xs.map .num))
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
