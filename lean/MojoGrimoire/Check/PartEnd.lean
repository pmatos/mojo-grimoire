import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.Exit
import MojoGrimoire.Check.Generics

/-!
Whether the value in a variable, or in a part of one, may be destroyed where
it is: what is left of it must be able to end, and its type must let Mojo
destroy it.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A part moved out whole starts afresh. Only the touches below it
survive for its end, including any field moved from a whole owner on
another branch. Overwriting a live refill inside a moved field would
destroy part of that field before it has been restored (#145). A tuple
taken apart ends with the elements left in it (`movesApart`, #1332). -/
def cannotEndPart (prog : Program) (v : VarState) (path : Path) : Bool :=
  let ts := if path.isEmpty then v.touched else below path v.touched
  let replacesRefill := !path.isEmpty && v.held.contains path && (above path v.moved).any (!·.isEmpty)
  !movesApart v.name && (replacesRefill || cannotEnd prog (partTy prog v.ty path) (partsWithin path v.uninit)
    (atOrBelow path v.moved) (partsWithin path v.held) ts (atOrBelow path v.pieces) 0)

/-- The part at `path` must be allowed to end before replacement or
destruction. -/
def checkPartEnd (prog : Program) (v : VarState) (path : Path) : CheckM Unit := do
  if cannotEndPart prog v path then
    flowThrowAt .ends (CheckError.partiallyDestroyed v.name)

/-- The parameter of a function of the library that gives each value which its argument holds to a closure (`deinit_with`,
#2051). The function takes them all out, so nothing is left in it that a call must destroy. -/
def emptiedName : Name := "$this"

/-- Rejects the destruction of the value at `path` in the variable `v` when it
must be destroyed by a call (#2051): its type lacks `Deinitable`, and some way
here leaves a value there. Of a value that is only partly built, the parts it
holds die one by one, and one that is emptied (`emptiedName`) holds none. It is an error of a stage of its own, which reads
explicit bodies. -/
def checkDeath (prog : Program) (v : VarState) (path : Path) : CheckM Unit := flowCheckAt .deaths do
  let whole := v.access matches .alias .. || holdsAll prog v.ty v.held path
  let parts := if whole then [path] else v.held.filter (path.isPrefixOf ·)
  if !standsForPack v.name && v.name != emptiedName && parts.any fun q => lacksBound prog (partTy prog v.ty q) "Deinitable" then
    throw (CheckError.missingExplicitDestruction v.name)

/-- Whether the part at `path` of the variable `v` ends with what is left in it: that of a tuple
taken apart (`movesApart`), and a whole value that ends field by field, a `deinit` parameter, which
an explicit program destroys whole where a `finally` fills it again after a `return` (#1592). -/
def endsAnyway (v : VarState) (path : Path) : Bool :=
  movesApart v.name || (v.access == .dying && path.isEmpty)

/-- An explicit destruction of the part at `path`: it must be allowed to end (`checkPartEnd`), but for
a value being built that is destroyed `ifPresent`, and for what ends anyway (`endsAnyway`). -/
def checkDropEnd (prog : Program) (v : VarState) (path : Path) (ifPresent : Bool) : CheckM Unit := do
  unless ifPresent && v.access == .constructing || endsAnyway v path do checkPartEnd prog v path

end MojoGrimoire.Check
