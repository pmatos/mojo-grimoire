import MojoGrimoireTest.SourceLines

/-!
Tests of hashers that a program declares and of the hash of a dictionary (#2056): what
a hasher is given, `hash` with the type of a hasher in brackets, and the errors of
both. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/hashers/` records it.
-/

namespace MojoGrimoireTest.Interp.OwnHashers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoireTest.SourceLines

/-- `Hs` keeps what it is given: the type and value of a number, and the length of
bytes. `P` has two fields and no `__hash__`. -/
private def structs : List String :=
  ["from std.hash import Hasher, DefaultHasher",
   "struct Hs(Defaultable, Hasher):", "    var s: String",
   "    def __init__(out self):", "        self.s = \"\"",
   "    def update(mut self, value: ImmSpan[Byte, _]):", "        self.s += \"b\" + String(len(value)) + \",\"",
   "    def _update_with_simd(mut self, value: SIMD[_, _]):",
   "        self.s += String(value.dtype) + \" \" + String(value) + \",\"",
   "    def finish(self) -> UInt64:", "        return UInt64(self.s.byte_length())",
   "@fieldwise_init", "struct P(Hashable):", "    var a: Int", "    var b: String"]

private def program (decls body : List String) : List String := structs ++ decls ++ inMain body

/-- What a program of `structs`, `decls` and a `main` of `body` prints, if it ends well. -/
private def shown (body : List String) (decls : List String := []) : Option (List String) :=
  match runLines (program decls body) with
  | some (.finished out) => some out
  | _ => none

/-- The error of such a program. -/
private def rejection (body : List String) (decls : List String := []) : Option CheckError :=
  match readLines (program decls body) with
  | .error (.rejected r) => some r.error
  | .error _ => none
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok _ => none

-- A number is given with its type, a floating-point number as its bits, and a text as
-- its bytes, an empty one too.
#guard shown ["var h = Hs()", "(1, True).__hash__(h)", "\"ab\".as_bytes()[0:].__len__().__hash__(h)", "print(h.s)"] ==
  some ["int 1,bool True,int 2,"]
#guard shown ["var h = Hs()", "Float32(1.5).__hash__(h)", "Float64(-0.0).__hash__(h)", "print(h.s)"] ==
  some ["uint32 1069547520,uint64 0,"]
#guard shown ["var h = Hs()", "P(1, \"abc\").__hash__(h)", "String().__hash__(h)", "print(h.s, h.finish())"] ==
  some ["int 1,b3,b0, 12"]

-- A number that the program passes itself stays what it is.
#guard shown ["var h = Hs()", "h._update_with_simd(Float64(-0.0))", "print(h.s)"] == some ["float64 -0.0,"]

-- A vector is given at once, with the bits of its floating-point lanes unless the program
-- passes it itself.
#guard shown ["var h = Hs()", "SIMD[DType.int32, 4](1, -2, 3, 4).__hash__(h)", "SIMD[DType.float32, 2](1.5, -0.0).__hash__(h)",
    "h._update_with_simd(SIMD[DType.float32, 2](1.5, -0.0))", "print(h.s)"] ==
  some ["int32 [1, -2, 3, 4],uint32 [1069547520, 0],float32 [1.5, -0.0],"]

-- `hash` makes a hasher of the type in brackets.
#guard shown ["print(hash[HasherType=Hs](P(1, \"abc\")), hash[Hs](3))"] == some ["9 6"]
#guard shown ["print(hash[HasherType=DefaultHasher](3) == hash(3))"] == some ["True"]
#guard rejection ["print(hash[HasherType=P](3))"] matches some (.typeMismatch ..)

-- A struct that lacks a method of `Hasher` is no hasher.
#guard rejection ["print(1)"]
    ["struct B(Hasher):", "    var n: Int", "    def update(mut self, value: ImmSpan[Byte, _]):", "        pass",
     "    def finish(self) -> UInt64:", "        return 0"] matches some (.traitConformance ..)

-- The hash of a dictionary does not depend on the order of its entries, and keys and
-- values are not alike in it.
#guard shown ["print(hash({1: 2, 3: 4}) == hash({3: 4, 1: 2}), hash({1: 2}) == hash({2: 1}))",
    "print(hash(Dict[Int, Int]()) == hash(0))"] == some ["True False", "True"]
#guard rejection ["var d = Dict[Int, Q]()", "print(hash(d))"]
    ["@fieldwise_init", "struct Q(Copyable):", "    var n: Int"] matches some (.typeMismatch ..)

end MojoGrimoireTest.Interp.OwnHashers
