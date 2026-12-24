import MojoGrimoire.Core.RangeType
import MojoGrimoire.Core.TypeLayout

/-!
Tests of the byte layout of types (#1903). Each number is one that the
pinned compiler prints, for `size_of`, `align_of` or the difference between
two addresses (`tests/sweep/layout/`), or for a list of one such element
(#1218).
-/

namespace MojoGrimoireTest.Core.TypeLayout

open MojoGrimoire.Core

private def struct (name : Name) (fields : List Ty) : StructDecl :=
  ⟨name, fields.mapIdx fun i t => (s!"f{i}", t), .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

private def table : List (Name × TypeLayout) :=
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

private def size (t : Ty) : Option Nat := (typeLayout table t).map (·.layout.size)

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
#guard [.struct "Loop", .struct "Text", .struct "Missing", .array (.str "t") 2, .str "t", .unknown].all
  fun t => size t == none
#guard size .noneType == some 0

/-- The size and the alignment of a type among the structs `structs`. -/
private def dimensions (structs : List StructDecl) (t : Ty) : Option (Nat × Nat) :=
  (typeLayout (structLayouts structs) t).map fun l => (l.layout.size, l.layout.alignment.bytes)

private def int (k : IntKind) : Ty := .num (.int k)
private def float (f : FloatFormat) : Ty := .num (.float f)

-- `sz_integers`, `sz_wide`, `sz_words`, `sz_floats`
#guard IntKind.all.map (fun k => dimensions [] (int k)) ==
  [8, 8, 1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32].map fun n => some (n, n)
#guard FloatFormat.all.all fun f => dimensions [] (float f) == some (f.width / 8, f.width / 8)
#guard SpecialFloatFormat.all.all fun f => dimensions [] (.num (.special f)) == some (1, 1)
#guard dimensions [] (.num .bool) == some (1, 1)
-- `sz_text`, `sz_pointers`, `sz_array`
#guard [.string, .list .string, .fn .nil .noneType false, .listIter .int (.view .reading)].map (dimensions []) ==
  [some (24, 8), some (24, 8), some (8, 8), some (16, 8)]
#guard [.array (int .uint32) 3, .array (int .uint32) 0, .array (.array (int .uint16) 3) 2].map (dimensions []) ==
  [some (12, 4), some (0, 4), some (12, 2)]

private def optional (t : Ty) (name : String) : StructDecl :=
  { struct (optionalName name) [] with fields := [(heldField, .list t)] }

private def named (n : Name) : Ty := .struct n

private def program : List StructDecl :=
  [struct "Small" [int .uint32, int .uint8], struct "Trivial" [int .uint8, int .uint16, int .uint8],
    struct "OneList" [.list .int], struct "Empty" [],
    { struct "Mixed" [] with fields :=
      [("a", int .uint8), ("small", named "Small"), ("b", int .uint8), ("empty", named "Empty"),
        ("c", int .uint8), ("o", named "Optional[UInt32]"), ("d", int .uint8), ("wide", int .uint128),
        ("s", .string), ("e", .bool)] },
    optional (int .uint8) "UInt8", optional .bool "Bool", optional (int .uint32) "UInt32",
    optional .int "Int", optional (int .uint128) "UInt128", optional (named "Small") "Small",
    optional (named "Empty") "Empty", optional .string "String", optional (.list .int) "List[Int]",
    optional (named "OneList") "OneList", optional (.array .string 1) "Array[String, 1]",
    optional (named "Optional[Int]") "Optional[Int]", optional (named "Optional[String]") "Optional[String]",
    struct "Tuple[String]" [.string], struct "Tuple[Bool, Int]" [.bool, .int],
    struct "Tuple[Tuple[String]]" [named "Tuple[String]"],
    struct "Tuple[UInt8, Optional[String]]" [int .uint8, named "Optional[String]"],
    struct "Tuple[UInt8, UInt128]" [int .uint8, int .uint128],
    optional (named "Tuple[String]") "Tuple[String]", optional (named "Tuple[Bool, Int]") "Tuple[Bool, Int]",
    optional (named "Tuple[Tuple[String]]") "Tuple[Tuple[String]]",
    optional (named "Tuple[UInt8, Optional[String]]") "Tuple[UInt8, Optional[String]]"]

private def sizes (names : List Name) : List (Option (Nat × Nat)) :=
  names.map fun n => dimensions program (named n)

-- `sz_struct`, `sz_tuple`
#guard sizes ["Small", "Trivial", "OneList", "Mixed", "Empty", "Tuple[UInt8, UInt128]"] ==
  [some (8, 4), some (6, 2), some (24, 8), some (80, 16), some (0, 1), some (32, 16)]
-- `sz_opt_flag`
#guard sizes (["UInt8", "Bool", "UInt32", "Int", "UInt128", "Small", "Empty"].map optionalName) ==
  [some (2, 1), some (2, 1), some (8, 4), some (16, 8), some (32, 16), some (12, 4), some (1, 1)]
-- `sz_opt_no_flag`, `sz_opt_flag_after_all`, `sz_opt_nested`
#guard sizes (["String", "List[Int]", "OneList", "Array[String, 1]", "Optional[Int]", "Optional[String]"].map optionalName) ==
  [some (24, 8), some (24, 8), some (32, 8), some (32, 8), some (24, 8), some (32, 8)]
-- `sz_opt_tuple`
#guard sizes (["Tuple[String]", "Tuple[Bool, Int]", "Tuple[Tuple[String]]", "Tuple[UInt8, Optional[String]]"].map optionalName) ==
  [some (24, 8), some (24, 8), some (24, 8), some (40, 8)]
-- `sz_ranges`
#guard [RangeForm.zero, .sequential, .strided].map (fun f =>
    let r := RangeType.mk f .int
    dimensions [r.decl] r.ty) == [some (16, 8), some (16, 8), some (32, 8)]

/-- The offsets of the fields of the struct `n`. -/
private def offsets (n : Name) : Option (List (Option Nat)) :=
  (program.find? (·.name == n)).map fun sd => sd.fields.map (fieldStart (structLayouts program) sd ·.1)

-- `of_fields`, `of_trivial`
#guard offsets "Mixed" == some ([0, 4, 12, 13, 13, 16, 24, 32, 48, 72].map some)
#guard offsets "Trivial" == some ([0, 2, 4].map some)

end MojoGrimoireTest.Core.TypeLayout
