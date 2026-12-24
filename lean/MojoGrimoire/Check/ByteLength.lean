import MojoGrimoire.Core.TypeLayout

/-!
The size that a call of a list's `byte_length` depends on (#1218). A list
has no element type when the program runs, so inference names the call
with the stride of its element type (`byteLengthName`), and the signature
(`MojoGrimoire.Check.listMethod`) and the run (`MojoGrimoire.Interp.listMethodRun`)
read it from the name. A type with no layout keeps the plain name, which
stays outside the subset (`MojoGrimoire.Parse.typedOutsideSubset`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name of a call of `byte_length` on a list whose elements have the
stride `k`, which may be 0. -/
def byteLengthName (k : Nat) : Name := s!"byte_length${k}"

/-- The stride that the method name `m` gives (`byteLengthName`). -/
def byteLengthSize (m : Name) : Option Nat :=
  if m.startsWith "byte_length$" then (m.drop 12).toString.toNat? else none

/-- The name of the method `m` called on a value of type `pt`:
`byte_length` of a list whose element type has a layout is named with its
stride. -/
def sizedMethodName (prog : Program) (pt : Option Ty) (m : Name) : Name :=
  if m == "byte_length" then
    match pt with
    | some (.list t) =>
      (typeLayout (structLayouts prog.structs prog.decorators) t).elim m (byteLengthName ·.layout.size)
    | _ => m
  else m

end MojoGrimoire.Check
