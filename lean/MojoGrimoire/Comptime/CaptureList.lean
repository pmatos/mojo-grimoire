import MojoGrimoire.Parse.LibraryValues
import MojoGrimoire.Comptime.Expression

/-!
What the capture list of a function inside another captures (#937).

The entries are read in order, then the variables that the default takes: those
that the body uses and no entry names, in the order of their first use
(`tests/sweep/closures/README.md`, points 2 and 3).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether a value of the type `t` is trivial: a move leaves the variable as
it was. -/
def isTrivial (prog : Program) : Ty → Bool
  | .num _ | .bool => true
  | .fn _ r _ => (appliedGeneric? r).isNone
  | .struct s => (findStruct prog s).any fun sd => sd.registerPassable || sd.conformances.contains trivialTrait
  | _ => false

/-- How a closure captures a variable: by a reference that only reads it or
that may change it, by a copy, or by a move. -/
inductive Way where
  | imm
  | mut
  | copy
  | move
  deriving DecidableEq

/-- Whether the closure refers to the variable. -/
def Way.refers (w : Way) : Bool := w == .imm || w == .mut

/-- A variable that a closure captures: its name, how, the place where it
stands in the function around the closure, and its type. -/
structure Captured where
  name : Name
  way : Way
  place : Place
  ty : Ty

/-- The captured variable `v` as the body of the closure sees it. Where the closure
refers to it, the origins in its type are unknown there, as those of a
parameter are: the variables that they name need not be captured (#1820). -/
def Captured.within (v : Captured) : Captured :=
  if v.way.refers && holdsPointer v.ty then { v with ty := closedTy (s!"{v.name}__held{·}") 0 v.ty } else v

/-- Whether the place `p` is a variable that the function being read refers to,
as a closure, or a part of one. -/
def isReferred (p : Place) : M Bool := do
  let st ← get
  let key := (st.reading.head?.map (·.place st.out)).getD ""
  pure (((st.passes.lookup key).getD []).any (·.param == rootOf p))

/-- What may be done with the variable at the place `p` in the function around
`sc`. One that this function refers to, as a closure, is not its own. -/
def holdHere (sc : Scope) (p : Place) : M Hold := do
  let h := holdOf (← get).out sc.within (sc.wrap []) 1000 p
  pure (if h == .owned && (← isReferred p) then .changing else h)

/-- Whether the place `p` is a parameter of the function around `sc` that takes a
value of the type `ty` as a copy of its own, which is no place in memory. What a
closure only reads of such a parameter is one too. This is a question of the
types that the program declares, and not of those that a generic one stands for. -/
def isPassedByValue (sc : Scope) (p : Place) (ty : Ty) : M Bool := do
  let st ← get
  pure (st.checking && (byValueIn st.out ty || ty.vector?.isSome) &&
    sc.within.params.any fun a => p == .var a.name && a.conv == .read)

/-- The variable `x`, captured as the word `mode` of the list says. -/
def capture (sc : Scope) (mode x : Name) : M Captured := do
  let some m := sc.names.lookup x | do
    let file := (← get).source
    let declared := file.funs.any (·.name == x) && !Parse.isLibraryValue x || file.structs.any (·.name == x)
    reject sc (if declared then .invalidCapture x else .unknownVariable x)
  let p ← match m with
    | .dynamic => pure (.var x)
    | .held p => pure p
    | .uncaptured => reject sc (.notCaptured x)
    | _ => reject sc (.invalidCapture x)
  let some ty ← typeOf sc (.place p) | reject sc (.invalidCapture x)
  let ty := settledTy ty
  if (mode == "ref" || mode == "mut") && (← isPassedByValue sc p ty) then reject sc (.immutablePlace p)
  let hold ← holdHere sc p
  let way : Way ← match mode with
    | "imm" => pure .imm
    | "ref" => pure (if hold == .fixed then .imm else .mut)
    | "mut" => do
      if hold == .fixed then
        if m matches .held _ then outside "a closure that changes a variable that another captures by `var`"
        reject sc (.immutablePlace p)
      pure .mut
    | "var" => do
      if !madeImplicitly (← get).out ty then reject sc (.implicitCopy ty)
      pure .copy
    | "var^" => do
      -- One that the function around it captured is a part of that closure
      -- (`closureError`).
      let part := m matches .held (.field (.var "self") _)
      if !part && hold == .fixed then reject sc (.transferFromBorrowed p)
      let origin := referredPlace (sc.wrap []) 100 p
      if (origin != p || (← isReferred p)) && !isTrivial (← get).out ty then
        addMove sc p
        return { name := x, way := .move, place := origin, ty }
      pure .move
    | _ => reject sc (.invalidCapture s!"{mode} {x}")
  pure { name := x, way, place := p, ty }

/-- The variables that the capture list `cs` captures for a body that uses the
names `uses`. -/
def capturedBy (sc : Scope) (cs : List Capture) (uses : List Name) : M (List Captured) := do
  let mut all : List Captured := []
  let mut other : Option Name := none
  for c in cs do
    match c.target with
    | none =>
      if other.isSome then reject sc (.duplicate c.mode)
      other := some c.mode
    | some (.place (.var x)) =>
      if all.any (·.name == x) then reject sc (.duplicate x)
      all := all ++ [← capture sc c.mode x]
    | some _ => reject sc (.invalidCapture c.mode)
  if let some mode := other then
    for x in uses.eraseDups do
      if !all.any (·.name == x) && (sc.names.lookup x).any (·.isVariable) then
        all := all ++ [← capture sc mode x]
  pure all

end MojoGrimoire.Comptime
