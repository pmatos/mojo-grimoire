import MojoGrimoire.Core.Layout
import MojoGrimoire.Core.Program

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

/-- The layout of the type `t`, where `table` holds the layouts of the
structs: `none` for a type that the model gives none, and for one that
holds such a type by value. A list's header ends the lookup, whatever its
elements. -/
def typeLayout (table : List (Name × Layout)) : Ty → Option Layout
  | .fn .. => some .int
  | .num (.int k) => match k.width with
    | 64 => some .int
    | 8 => some .bool
    | _ => none
  | .num .bool => some .bool
  | .num (.float f) => match f.width with
    | 64 => some .int
    | 8 => some .bool
    | _ => none
  | .num (.special _) => none
  | .bool => some .bool
  | .string => some .string
  | .list _ => some .list
  | .array t n => (typeLayout table t).map (·.array n)
  | .struct s => table.lookup s
  | .str _ | .noneType | .unknown | .listIter .. => none

/-- The layouts of the structs `structs`. Each round lays out the structs
whose fields the previous round could, and there are as many rounds as
structs, so that a struct may be declared after one that holds it, and one
that holds itself by value has no layout. -/
def structLayouts (structs : List StructDecl) : List (Name × Layout) :=
  structs.foldl (fun table _ => structs.filterMap fun sd =>
    (sd.fields.mapM fun f => typeLayout table f.2).map fun fs => (sd.name, .aggregate fs)) []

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
      (typeLayout (structLayouts prog.structs) t).elim m (byteLengthName ·.size)
    | _ => m
  else m

end MojoGrimoire.Check
