import MojoGrimoire.Interp.Machine
import MojoGrimoire.Parse.Niches

/-!
What stands in memory for a value that is not there: an element with no value (#1226), and
what an empty optional value holds (#2509).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- What stands for an element of the type `t` that was never given a value: that of
each field for a struct, of each element for an array, and the missing bytes of
a number. The end of one that needs no destruction (`trivialType`) does nothing. -/
def unsetOf (prog : Program) (trivial : List Name) : Nat → Ty → Value
  | n + 1, .struct s => match dataStruct prog s with
    | some sd => .struct (heldStruct s) (sd.fields.map fun (f, t) => (f, unsetOf prog trivial n t))
    | none => loud
  | n + 1, .array t k => .packed (List.replicate k (unsetOf prog trivial n t))
  | _, t =>
    if t matches .num _ | .bool then (Value.ofBytes t (List.replicate (numberSize t) none)).getD loud
    else if trivialType trivial t then .struct someBytes [("", .uninit)] else loud
where
  loud : Value := .struct unsetName [("", .uninit), ("", .bool true)]

/-- Gives the optional value at `r` its element, if it has none and a number says that it is empty
(`Parse.nicheOf?`): the one with the number -1 and with no other value. A program that comes by the address
finds the number there, and the optional value stays empty until the program changes it. -/
def fillEmpty (r : Ref) : StepM Unit := do
  let m ← get
  let some (.struct s fs) := m.store[r.loc]?.bind (·.get r.path) | pure ()
  let some (.list es _) := fs.lookup heldField | pure ()
  unless es.isEmpty && isOptionalName s do return
  let prog : Program := { structs := m.book.structs, funs := [] }
  let some (.list t) := (findStruct prog s).bind (·.fields.lookup heldField) | pure ()
  let some niche := Parse.nicheOf? prog.structs m.book.layouts 64 t | pure ()
  let held := (unsetOf prog m.trivial.get 64 t).set (niche.map .field) (.ofNumber (.ofInt (.int .int32) (-1)))
  let some v := held.bind fun v => m.store[r.loc]?.bind (·.set (r.path ++ [.field heldField]) (.packed [v])) | pure ()
  modify fun m => { m with store := m.store.set! r.loc v }

/-- `fillEmpty` for each optional value on the way that `r` names, and on the way to each number that its last step shows. -/
def fillAround (r : Ref) : StepM Unit := do
  let ways : List (List Step) := match r.path.getLast? with
    | some (.bytes w) => w.pieces.map fun (p : WindowPiece) => r.path.dropLast ++ p.steps
    | _ => [r.path]
  for way in ways do
    for (step, i) in way.zipIdx do
      if step == .field heldField then fillEmpty { r with path := way.take i }

/-- The part at `r`, if there is one, after `fillAround` if there was none before. -/
def partAt (r : Ref) : StepM (Option Value) := do
  if let some w := (← get).store[r.loc]?.bind (·.get r.path) then return some w
  fillAround r
  return (← get).store[r.loc]?.bind (·.get r.path)

end MojoGrimoire.Interp
