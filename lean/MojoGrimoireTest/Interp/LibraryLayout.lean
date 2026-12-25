import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the layout of types of the library, and of the arguments that a call passes in registers
(#1903), and of the text of a pointer (#1822). The sizes and the outputs are the pinned compiler's (`tests/sweep/layout/`).
-/

namespace MojoGrimoireTest.Interp.LibraryLayout

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program of the lines `lines` prints. -/
private def printed (lines : List String) : Option (List String) :=
  match parseSubset ("\n".intercalate lines ++ "\n") with
  | .ok prog => match run prog 100000 with
    | .finished out => some out
    | _ => none
  | .error _ => none

/-- The size and the alignment that a program prints for each of the types `types`. -/
private def sizes (types : List String) : Option (List String) :=
  printed (["from std.sys import align_of, size_of", "from std.utils import Variant",
    "from std.collections import Counter, Deque", "def size[T: AnyType]():",
    "    print(size_of[T](), align_of[T]())", "def main():"] ++ types.map fun t => s!"    size[{t}]()")

-- A vector lies at a multiple of its own size, in an array, a tuple and an optional value too.
#guard sizes ["SIMD[DType.bool, 4]", "Array[SIMD[DType.uint8, 16], 3]", "Tuple[UInt8, SIMD[DType.uint64, 4]]",
  "Optional[SIMD[DType.uint32, 4]]"] == some ["4 4", "48 16", "64 32", "32 16"]
-- A collection has a header of a fixed size.
#guard sizes ["Counter[Int]", "Deque[Int]", "Optional[Counter[Int]]", "Tuple[Dict[Int, Int], UInt8]"] ==
  some ["64 8", "56 8", "72 8", "72 8"]
-- A `Variant` has room for the largest of its types, and a byte that says which one it holds.
#guard sizes ["Variant[Int, String]", "Variant[UInt8, UInt16]", "Variant[UInt8, Bool]",
  "Optional[Variant[Int, String]]"] == some ["32 8", "4 2", "2 1", "40 8"]
#guard sizes ["Slice", "type_of(range(UInt8(3)))", "type_of(range(UInt8(1), UInt8(9), UInt8(2)))",
  "Tuple[Error, UInt8]"] == some ["48 8", "2 1", "16 8", "48 8"]

/-- A call of `f`, whose `read` parameter `x` has the type `type`, that stores `new` to the argument through a
pointer before it prints `x`. The argument starts as `old`. -/
private def stored (type old new shown : String) : Option (List String) :=
  printed ["comptime Raw = MutUntrackedOrigin", "@fieldwise_init", "struct Plain(Copyable, Movable):", "    var a: Int",
    s!"def f(x: {type}, p: Pointer[{type}, Raw]):", s!"    p[] = {new}", s!"    print({shown.replace "?" "x"})",
    "def main():", s!"    var v: {type} = {old}",
    s!"    f(v, Pointer[{type}, Raw](unsafe_from_address=Int(Pointer(to=v))))", s!"    print({shown.replace "?" "v"})"]

-- A number, and a tuple of numbers, are passed as their bits, so the store does not change the parameter. Another
-- struct is passed as its place (`ca_store_*`).
#guard stored "Int" "1" "9" "?" == some ["1", "9"]
#guard stored "Tuple[Int, Int]" "(1, 2)" "(9, 9)" "?[0]" == some ["1", "9"]
#guard stored "Plain" "Plain(1)" "Plain(9)" "?.a" == some ["9", "9"]

-- The text of a pointer is its address.
#guard printed ["def main():",
  "    var p = Pointer[List[Int], ImmUntrackedOrigin](unsafe_from_address=171)", "    print(p, String(p), [p])",
  "    print(repr(p))"]
  == some ["0xab 0xab [0xab]", "Pointer[mut=False, List[SIMD[DType.int, 1]], address_space=AddressSpace.generic](0xab)"]

end MojoGrimoireTest.Interp.LibraryLayout
