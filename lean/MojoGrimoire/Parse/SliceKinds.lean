import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Parse.SliceTypes

/-!
The two kinds of slices (#2047), `ContiguousSlice` and `StridedSlice` of
`std.builtin.builtin_slice`, as declarations in the language itself.

A written slice `a:b:c` becomes a `Slice` for a parameter of that type, and one of
these for a parameter of its kind: it is strided when it has a step that is not `None`.
None of the three types converts to another.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The names of the types of a slice without a step and with one. -/
def contiguousName : Name := "ContiguousSlice"
@[inherit_doc contiguousName] def stridedName : Name := "StridedSlice"

/-- The declarations of the two types. A strided slice gives its parts to no program. -/
def sliceKindsSource : String := "
struct ContiguousSlice(ImplicitlyCopyable, Writable):
    var start: Optional[Int]
    var end: Optional[Int]

    def __init__(out self, start: Optional[Int], end: Optional[Int], step: Optional[Int]):
        self.start = start
        self.end = end

    def indices(self, length: Int) -> Tuple[Int, Int]:
        var parts = Slice(self.start, self.end, None).indices(length)
        return (parts[0], parts[1])

    def write_to(self, mut writer: Some[Writer]):
        writer.write(Slice(self.start, self.end, None))

struct StridedSlice(ImplicitlyCopyable, Writable):
    var _parts: Slice

    def __init__(out self, start: Optional[Int], end: Optional[Int], step: Optional[Int]):
        self._parts = Slice(start, end, step)

    def indices(self, length: Int) -> Tuple[Int, Int, Int]:
        return self._parts.indices(length)

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self._parts)
"

/-- The program `prog`, parsed from the tokens `toks`, with the two types after its own
declarations if it imports one of them. -/
def withSliceKinds (toks : List Token) (prog : Program) : Program :=
  let own := prog.structs.map (·.name) ++ prog.funs.map (·.name) ++ prog.constants.map (·.name)
  let kinds := [contiguousName, stridedName]
  if own.any kinds.contains || !(importsOf toks).any kinds.contains then prog else
  match parseRaw sliceKindsSource with
  | .error _ => prog
  | .ok lib => withDeclarations prog lib

/-- The written slice `e` as a value of its kind, if one of the parameters of the
types `ts` takes one: the subscripts of that struct tell the kinds apart. -/
def ofKind (ts : List Ty) (e : Expr) : Expr :=
  if !ts.any (fun t => t == .struct contiguousName || t == .struct stridedName) then e else
  match e with
  | .call f [a, b, c] =>
    if f != sliceMaker then e else
      .call (if c matches .place (.var "None") then contiguousName else stridedName) [a, b, c]
  | e => e

end MojoGrimoire.Parse
