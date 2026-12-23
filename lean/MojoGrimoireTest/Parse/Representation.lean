import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `repr` (#1824). Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/functions/` records it.
-/

namespace MojoGrimoireTest.Parse.Representation

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Structs that write themselves in each way that `repr` tells apart. -/
private def writers : List String :=
  ["@fieldwise_init", "struct Q(Writable, Copyable):", "    var n: Int", "    var s: String",
   "@fieldwise_init", "struct W(Writable, Copyable):", "    var n: Int",
   "    def write_to(self, mut w: Some[Writer]):", "        w.write(\"W\", self.n)",
   "@fieldwise_init", "struct L(Writable, Copyable):", "    var n: Int",
   "    def write_repr_to(self, mut w: Some[Writer]):", "        w.write(\"L<\", self.n, \">\")",
   "@fieldwise_init", "struct N(Copyable):", "    var n: Int"]

/-- The program of the structs `writers` and a `main` whose body is `body`. -/
private def program (body : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (writers ++ "def main():" :: body.map ("    " ++ ·)))

/-- What `print(repr(e))` prints, for the text `e` of an expression. -/
private def shown (e : String) : Option (List String) :=
  match program [s!"print(repr({e}))"] with
  | .ok prog => if let .finished ls := run prog 100000 then some ls else none
  | .error _ => none

/-- Whether no overload of `repr` takes the expression whose text is `e`. -/
private def unmatched (e : String) : Bool :=
  match program [s!"print(repr({e}))"] with
  | .ok prog => if let .rejected r := run prog 100000 then r.error matches .noMatchingInit _ else false
  | .error _ => false

#guard shown "1" == some ["Int(1)"]
#guard shown "Int8(3)" == some ["Int8(3)"]
#guard shown "1.5" == some ["Float64(1.5)"]
#guard shown "True" == some ["True"]
#guard shown "None" == some ["None"]
#guard shown "\"it's\"" == some ["'it\\'s'"]
#guard shown "List[Int]()" == some ["List[SIMD[DType.int, 1]]([])"]
#guard shown "(1, \"x\")" == some ["Tuple[SIMD[DType.int, 1], String](Int(1), 'x')"]
#guard shown "(True,)" == some ["Tuple[Bool](True,)"]
#guard shown "Optional[Int](3)" == some ["Optional[SIMD[DType.int, 1]](Int(3))"]
#guard shown "Optional[String]()" == some ["Optional[String](None)"]
#guard shown "Error(\"x\")" == some ["Error('x')"]

-- Structs.
#guard shown "Q(1, \"a\")" == some ["Q(n=Int(1), s='a')"]
#guard shown "W(1)" == some ["W(n=Int(1))"]
#guard shown "L(1)" == some ["L<1>"]
#guard shown "[L(1), L(2)]" == some ["Array[L, 2]([L<1>, L<2>])"]
#guard unmatched "N(1)"
#guard unmatched "range(3)"

-- The names of types inside others.
#guard shown "[[True]]" == some ["Array[Array[Bool, 1 : SIMD[DType.int, 1]], 1]([Array[Bool, 1]([True])])"]
#guard shown "List[Tuple[Int, Bool]]()" == some ["List[Tuple[<unprintable>, {}]]([])"]
#guard shown "List[List[Optional[Int]]]()" ==
  some ["List[List[std.collections.optional.Optional[SIMD[DType.int, 1]]]]([])"]
#guard shown "List[List[Q]]()" == some ["List[List[main.Q]]([])"]

end MojoGrimoireTest.Parse.Representation
