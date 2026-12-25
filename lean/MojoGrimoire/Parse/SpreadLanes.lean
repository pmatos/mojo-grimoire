import MojoGrimoire.Core.SpreadLanes
import MojoGrimoire.Parse.VectorCalls

/-!
Calls of the methods of a pointer that move the lanes of a vector to and from places with gaps between them
(#1822, `MojoGrimoire.Core.spreadMoves`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the type `t` is that of an integer. -/
def isWhole (t : Option Ty) : Bool := t matches some (.num (.int _)) | some .int

/-- The call of the method `m` of the pointer `self`, one of `spreadMoves`, with the inferred arguments `rest`. The
number of lanes is the argument `width` in brackets, or that of the value or the offsets. An argument of another type
stays as it is, so the call is a mismatch of types. -/
def spreadLanes (m : Name) (self : Operand) (rest : List Operand) : Option Operand := do
  let .listIter t (.pointer ..) ← self.2 | none
  let base := plainMethod m
  let params ← spreadMoves.lookup base
  let (m, names) := match m.splitOn "$" with
    | [m, names] => (m, names.splitOn ",")
    | _ => (m, params.take rest.length)
  let p : Place := match self.1 with
    | .place p => p
    | e => .deref "$refPointer" e
  let es := rest.map (borrowedTransfer ·.1)
  let failed (m : Name) : Operand := (.method p m es, none)
  if names.length != rest.length then return failed (misboundCallee .extra)
  if let some x := names.find? (!params.contains ·) then return failed (misboundCallee (.unexpected x))
  let required := params.filter fun x => x != "mask" && x != "default"
  if let some x := required.find? (!names.contains ·) then return failed (misboundCallee (.missing x))
  -- A pointer to no number is no receiver (`MojoGrimoire.Check.spreadError?`).
  let .num lane := t | return failed (SpreadMove.name ⟨base, ⟨.bool, 1⟩, .int .int, names⟩)
  let arg (x : Name) : Option Operand := (names.zip rest).lookup x
  let some (_, brackets) := laneArgs? m | return (.call vectorOutside (self.1 :: es), none)
  let offsets := (arg "offset").bind fun r => (given .int r).2.bind Ty.vector? <|> r.2.bind Ty.vector?
  let counted : Int := match offsets, (arg "val").bind lanesOf with
    | some v, _ | none, some v => v.length
    | none, none => 1
  if base == "unsafe_strided_load" && brackets.isEmpty then return failed (misboundCallee (.missing "width"))
  let some width := laneNumber brackets 0 "width" (some counted) | return failed (noMatchName base)
  let move : SpreadMove := ⟨base, ⟨lane, width.toNat⟩, offsets.elim (.int .int) (·.lane), params.filter names.contains⟩
  if !move.moved.wellFormed then return failed (noMatchName base)
  if !(move.offset matches .int _) then return (.call (unmetCallee false base) (self.1 :: es), none)
  let args := move.given.map fun x =>
    let r := (arg x).getD (.int 0, none)
    if x == "stride" && isWhole (given .int r).2 then (intIndex .int (given .int r), some .int) else given (move.paramTy x) r
  pure (.method p move.name (args.map (borrowedTransfer ·.1)), some (if move.writes then .noneType else move.moved.ty))

end MojoGrimoire.Parse
