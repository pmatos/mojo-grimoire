import MojoGrimoire.Check.Operation

/-!
The calls of `copy` that have no value to copy: on a value whose type has no
attributes, and on the name of a type.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether a value of the type `t` has no attributes, not even
`.copy()`: `None`, a function value (#418), and the member `value` of a literal of a text (#238). -/
def noAttributes (t : Ty) : Bool :=
  t == .noneType || t matches .fn .. || calledTy t || t == .struct (typeValueName literalValueName)

/-- Rejects `T.copy()` where `T` names a type that has `copy`, with no
variable in scope of that name: the name gives the call no value to copy, so
an argument is missing (`arityMismatch`, #1597). -/
def rejectNamedCopy (prog : Program) (p : Place) : CheckM Unit := do
  if let .var x := p then
    if (← findVar x).isNone && namesType prog x && copyingOf prog (namedTy x) != .none then
      throw (.arityMismatch "copy" 1 0)

/-- Look up the type without visiting any index. Reject the `copy` of a type's
name first (`rejectNamedCopy`), or a missing member on a struct name. Among typed receivers `None` and function values lack
`.copy()` here (#131). In that case type the place before reporting
the missing attribute. Otherwise leave its indices to `checkIndices`
so a copy nested in an index is checked just once (#815). -/
def rejectNoneCopy (prog : Program) (p : Place) (typing : CheckM Unit) : CheckM Unit := do
  rejectNamedCopy prog p
  rejectLackedCall prog p "copy"
  let t ← tryCatch (placeTy prog p) fun _ => pure .unknown
  rejectMisfit (if noAttributes t then some (.unknownAttribute (typeName t) "copy") else none) typing

end MojoGrimoire.Check
