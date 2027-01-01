import MojoGrimoire.Core.Layout
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Program
import MojoGrimoire.Core.RangeType
import MojoGrimoire.Core.Quick.Slice
import MojoGrimoire.Core.Vector

/-!
The byte layout of each type (#1903): how many bytes its values take, and
where their parts start. A struct is laid out from the layouts of its
fields, so a program's structs are laid out first (`structLayouts`), and a
type is looked up in the result (`typeLayout`).
-/

namespace MojoGrimoire.Core

/-- The layout of a type, and whether its values leave a pattern of their
bytes unused, which an optional value of the type then uses for nothing
(`Layout.optional`). -/
structure TypeLayout where
  layout : Layout
  spare : Bool := false

/-- The number of bits of a value of the number type `t`. A `Bool` fills a
byte. -/
def numberBits : NumTy → Nat
  | .int k => k.width
  | .bool => 8
  | .float f => f.width
  | .special f => f.width

/-- The layout of the number type `t`: as many bytes as its bits fill. -/
def numberLayout (t : NumTy) : Layout := .number (Nat.log2 (numberBits t / 8))

/-- The layout of a type of the library that the model builds in another way than the compiler does, named
`s`: a vector lies at a multiple of its own size, and a table keeps its entries elsewhere. -/
def libraryLayout? (s : Name) : Option TypeLayout :=
  if s == staticName then some ⟨.view, true⟩
  else if isDictTy (.struct s) || isCounterTy (.struct s) || isSetTy (.struct s) then some ⟨.table, false⟩
  else if let some v := VectorTy.ofName? s then some ⟨.vector (numberLayout v.lane) v.length, false⟩
  else none

/-- The layout of the type `t`, where `table` holds those of the structs:
`none` for a type that has no value in memory, for one that the model gives
no layout, and for one that holds such a type by value. A list and a text
keep what they hold elsewhere, so it makes no difference. -/
def typeLayout (table : List (Name × TypeLayout)) : Ty → Option TypeLayout
  | .num t => some ⟨numberLayout t, false⟩
  | .bool => some ⟨.bool, false⟩
  | .string => some ⟨.string, true⟩
  | .list _ => some ⟨.list, true⟩
  | .listIter _ (.view _) | .listIter _ (.held ..) => some ⟨.view, true⟩
  | .fn .. => some ⟨.pointer, false⟩
  | .listIter _ (.pointer ..) => some ⟨.pointer, true⟩
  | .noneType => some ⟨.aggregate [], false⟩
  | .array t n => (typeLayout table t).map fun e => ⟨e.layout.array n, false⟩
  | .struct s =>
    if let some l := libraryLayout? s then some l else
    if let some l := table.lookup (heldStruct s) then some l else
    if s == "Error" then some ⟨.error, false⟩ else
    (rangeType? (.struct s)).bind fun r => match r.elem with
      | .num t => some ⟨.aggregate (r.fields.map fun f => if f.2 == .int then .int else numberLayout t), false⟩
      | _ => none
  | .str _ | .unknown | .listIter .. => none

/-- Whether `sd` is one of the library's types that hold the number of an open file and nothing else
(#2509). -1 is the number of no file, so an optional value of the type needs no flag. Only the names that no program
can write tell these types from its own. -/
def holdsDescriptor (sd : StructDecl) : Bool :=
  sd.methods.any (·.name == "$number") || sd.fields.any (·.1 == "$file") && sd.fields.all (["$file", "_fd"].contains ·.1)

/-- Whether `sd` is one of those types that a view of an open file is made of, or the view. The number alone is none. -/
def lendsDescriptor (sd : StructDecl) : Bool := holdsDescriptor sd && !(sd.fields matches [("_value", .num _)])

/-- Whether `t` is one of those types whose number is all that it holds, as an `int` of C. -/
def isDescriptorTy (prog : Program) : Ty → Bool
  | .struct s => (prog.structs.find? (·.name == heldStruct s)).any fun sd => holdsDescriptor sd && sd.fields.map (·.1) == ["_value"]
  | _ => false

/-- The layout of the struct `sd`. Its fields lie in the order of their
declaration. A tuple is laid out as a struct, and leaves a pattern unused
where one of its elements does, and so do the owners of memory of the library, which
start with a pointer. An optional value is what it may hold, and a
flag where that leaves none unused, and a `Variant` has room for each of its types in one place. A vector is
its own alignment, as a number is. A `MaybeUninit` is
laid out as the value that it has room for, and leaves no pattern unused. The decorators `ds` may raise the
alignment of a struct. -/
def structLayout (table : List (Name × TypeLayout)) (sd : StructDecl) (ds : List Decorator := []) :
    Option TypeLayout := do
  if holdsDescriptor sd then return ⟨.number 2, true⟩
  if isOptionalName sd.name then
    let (f, t) ← sd.fields.head?
    let held ← typeLayout table (heldBy f t)
    return ⟨.optional held.layout held.spare, false⟩
  if let some v := (Ty.struct sd.name).lanes? then
    return ⟨.number (Nat.log2 (numberBits v.lane / 8 * v.length)), false⟩
  if isVariantName sd.name then
    let held ← sd.fields.mapM fun (f, t) => typeLayout table (heldBy f t)
    return ⟨.variant (held.map (·.layout)), false⟩
  if let (some g, [(_, .listIter t _)]) := (genericOf? sd.name, sd.fields) then
    if g == maybeOwner then return ⟨(← typeLayout table t).layout, false⟩
  let fields ← sd.fields.mapM fun f => typeLayout table f.2
  return ⟨(Layout.aggregate (fields.map (·.layout))).raised ⟨(← alignmentOf ds).log2⟩,
    ownsMemory sd.name || isTupleName sd.name && fields.any (·.spare)⟩

/-- The layouts of the structs `structs`, with their decorators. Each round lays out the structs
whose fields the previous round could, and there are as many rounds as
structs, so that a struct may be declared after one that holds it, and one
that holds itself by value has no layout. -/
def structLayouts (structs : List StructDecl) (decorators : List (Name × List Decorator) := []) :
    List (Name × TypeLayout) :=
  structs.foldl (fun table _ => structs.filterMap fun sd =>
    (structLayout table sd ((decorators.lookup sd.name).getD [])).map (sd.name, ·)) []

/-- The offset of the field `f` of the struct `sd`, from the start of the
struct. -/
def fieldStart (table : List (Name × TypeLayout)) (sd : StructDecl) (f : Name) : Option Nat := do
  let before := sd.fields.takeWhile (·.1 != f)
  let field ← sd.fields.find? (·.1 == f)
  let layouts ← before.mapM fun g => typeLayout table g.2
  let own ← typeLayout table field.2
  return Layout.fieldOffset (layouts.map (·.layout)) own.layout

end MojoGrimoire.Core
