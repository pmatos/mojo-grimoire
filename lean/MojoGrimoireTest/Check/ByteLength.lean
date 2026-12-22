import MojoGrimoire.Check.ByteLength

/-!
Tests of the sizes and names behind a list's `byte_length` (#1218). Each
size is what the pinned compiler prints for a list of one such element.
-/

namespace MojoGrimoireTest.Check.ByteLength

open MojoGrimoire.Core MojoGrimoire.Check

private def struct (name : Name) (fields : List Ty) : StructDecl :=
  ⟨name, fields.mapIdx fun i t => (s!"f{i}", t), .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

private def table : List (Name × Layout) :=
  structLayouts [
    struct "IB" [.int, .bool], struct "BIB" [.bool, .int, .bool], struct "BB" [.bool, .bool],
    struct "E" [], struct "Mix" [.struct "BB", .bool, .struct "IB"],
    struct "IBThenBool" [.struct "IB", .bool],
    struct "ArrayFirst" [.array .bool 3, .int, .bool], struct "ListFirst" [.list .int, .bool],
    struct "EBE" [.struct "E", .bool, .struct "E"], struct "EInt" [.struct "E", .int],
    struct "BEB" [.bool, .struct "E", .bool], struct "Zero" [.bool, .array .int 0, .bool],
    struct "Empties" [.bool, .array (.struct "E") 3, .bool],
    struct "Pairs" [.bool, .array (.struct "BoolInt") 2], struct "BoolInt" [.bool, .int],
    struct "Loop" [.struct "Loop"], struct "Node" [.list (.struct "Node")],
    struct "Text" [.str "t"]]

private def size (t : Ty) : Option Nat := (typeLayout table t).map (·.size)

#guard size .int == some 8
#guard size .bool == some 1
#guard size (.list .int) == some 24
#guard size (.list .bool) == some 24
#guard size (.list (.str "t")) == some 24

#guard ["IB", "BIB", "BB", "E", "Mix", "IBThenBool"].map (size <| .struct ·) ==
  [some 16, some 24, some 2, some 0, some 24, some 24]
#guard ["ArrayFirst", "ListFirst", "EBE", "EInt", "BEB"].map (size <| .struct ·) ==
  [some 24, some 32, some 1, some 8, some 2]
-- `Pairs` holds a struct declared after it.
#guard ["Zero", "Empties", "Pairs", "Node"].map (size <| .struct ·) ==
  [some 16, some 2, some 40, some 24]

#guard [.array .bool 3, .array .int 3, .array .int 0].map size == [some 3, some 24, some 0]
#guard ["IB", "BB", "E"].map (fun s => size (.array (.struct s) 3)) == [some 48, some 6, some 0]
#guard [.array (.list .int) 2, .array (.array .bool 3) 2].map size == [some 48, some 6]

-- A struct that holds itself by value, or a type the model gives no
-- layout, has none.
#guard [.struct "Loop", .struct "Text", .struct "Missing", .array (.str "t") 2, .str "t", .noneType, .unknown].all
  fun t => size t == none

#guard [0, 1, 8, 24, 100].all fun k =>
  byteLengthSize (byteLengthName k) == some k && baseName (byteLengthName k) == "byte_length"
#guard ["byte_length", "byte_length$", "byte_length$x", "__len__", "concat$2"].all
  fun m => byteLengthSize m == none

end MojoGrimoireTest.Check.ByteLength
