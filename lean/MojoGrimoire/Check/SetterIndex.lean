import MojoGrimoire.Check.LiteralFit

/-!
The indices of a subscript read late that its setter takes `mut`, which
the setter may change when it stores the subscript back (#1582).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects the index `e` that the setter `s` takes `mut`, unless it is
located somewhere that may change (`locOf`): a place that may not, or a
reference into one, is `immutablePlace`; a value built for it is a
temporary (`temporaryPassedMut`). -/
def requireLocatedIndex (prog : Program) (s : Name) (e : Expr) : CheckM Unit := do
  match ← locOf prog e with
  | some (_, true) => pure ()
  | some (os, _) => throw (CheckError.immutablePlace (os.headD (.var s)))
  | none => throw (temporaryPassedMut s)

/-- Whether the place `p` lies in an index that a write saves by value
before it reads it again (`$index`): a temporary, that may not be changed
through. -/
def savedIndex (p : Place) : Bool := (splitPlace p).1.startsWith "$index"

mutual
/-- Rejects the index `e` that the setter `s` takes `mut`, which its
getter takes `late` (`argTurn`), unless the setter may change it. A
subscript read late that is no reference into its receiver
(`refElement`), so taken, is changed through the reference it returns when
that may be changed through, into no index saved by value
(`savedIndex`), and is stored back by its own setter
otherwise: its receiver
must be a place that may change, and so must the indices that its own
setter takes `mut`, at any depth. A literal of one `Int` is a value built
for it, a temporary, even when its element is a place that may change
(`intSingle?`). Any other index must be located somewhere that may change
(`requireLocatedIndex`). -/
def requireMutableIndex (prog : Program) (s : Name) (late : Bool) : Expr → CheckM Unit
  | .withDrops e _ _ _ => requireMutableIndex prog s late e
  | e@(.call g (.place q :: rest)) => do
    if late && storedGetter prog e then
      if refGetter prog e then
        if let some (os, true) ← locOf prog e then
          unless os.any savedIndex do return
      requireMutableArg prog q .call
      if let some (s', gps, sps) := setterParams? prog g then
        requireMutableIndices prog g s' gps.tail sps.tail rest
    else requireLocatedIndex prog s e
  | e => if (intSingle? e).isSome then throw (temporaryPassedMut s)
    else requireLocatedIndex prog s e

/-- Rejects an index among `args` of the late getter `g`, for its
parameters `gps`, that its setter `s` takes `mut`, for `sps`, and may not
change (`requireMutableIndex`). -/
def requireMutableIndices (prog : Program) (g s : Name) :
    List Param → List Param → List Expr → CheckM Unit
  | gp :: gps, sp :: sps, a :: args => do
    if sp.conv == .mutable then requireMutableIndex prog s (argTurn prog g (some gp) a == .late) a
    requireMutableIndices prog g s gps sps args
  | _, _, _ => pure ()
end

end MojoGrimoire.Check
