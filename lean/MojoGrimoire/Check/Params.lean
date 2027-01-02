import MojoGrimoire.Check.Places
import MojoGrimoire.Core.Closure

/-!
How a function holds each of its parameters on entry: the convention of a
parameter, and the parts of it that are uninitialized when the body starts.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name of the part that a view passed to a `ref` parameter shows of what the
parameter names: unlike a `read` one, the parameter has a place in memory (#1225). -/
def refPart : Name := "$ref"

/-- The default parameter record. An `out` parameter starts constructing
a fresh value and every other convention starts wholly initialized.
The receiver-specific rules for `out self` are in `bodyStates`. What a view
passed to the function shows is known by the parameter's own name alone, and
only a view declared as one that changes its elements can change them
(#1225). A `var` or `mut` view may be assigned another view, a `read` or a `ref` one may not
(`VarState.assignableView`). The body of a closure may change what the closure holds. -/
def paramState (prm : Param) : VarState :=
  match prm.conv with
  | .read => ⟨prm.name, prm.ty, if prm.isCalledClosure then .mutable else fixed .readOnly, [], [], [[]], [], []⟩
  | .ref => ⟨prm.name, prm.ty, fixed .refParam [.part refPart], [], [], [[]], [], []⟩
  | .mutable => ⟨prm.name, prm.ty, held .mutable, [], [], [[]], [], []⟩
  | .owned => ⟨prm.name, prm.ty, held .owned, [], [], [[]], [], []⟩
  | .out => ⟨prm.name, prm.ty, .constructing, [[]], [], [], [], []⟩
  | .deinit => ⟨prm.name, prm.ty, .dying, [], [], [[]], [], []⟩
where
  /-- The access `a`, but for a view that changes its elements, which shows the part
  `s` of what the parameter names. -/
  fixed (a : Access) (s : List ShapeStep := []) : Access :=
    if prm.ty matches .listIter _ (.view .changing) then .alias [.var prm.name] [(prm.name, s)] true false else a
  /-- The access `a`, but for a view, which may be assigned. -/
  held (a : Access) : Access := match prm.ty with
    | .listIter _ (.view k) => .alias [.var prm.name] [(prm.name, [.part prm.name])] (k == .changing) false
    | _ => a

end MojoGrimoire.Check
