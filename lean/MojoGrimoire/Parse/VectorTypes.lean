import MojoGrimoire.Check.VectorCalls
import MojoGrimoire.Core.SpreadLanes
import MojoGrimoire.Parse.Library

/-!
The declarations of the types of vectors (#1813).

The struct of a vector type holds what a program can look up in it: its
lanes by a subscript, its length, its truth, its comparison for equality, the
search for a lane, and its text. Each is a call of the operation on vectors of
that name (`MojoGrimoire.Core.VectorCall`), and so are the operators and the
other methods, which inference finds by their names.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The members of a vector: `V` stands for its type, `T` for that of a
lane, `N` for the number of lanes, and the names that end in `Of` for
operations on it. -/
def vectorSource : String := "
struct V(ImplicitlyCopyable, TrivialRegisterPassable, Equatable, Boolable, Sized, Hashable, Writable):
    var _lanes: Array[T, N]

    def __getitem__(self, idx: Int) -> T:
        return LaneOf(self, idx)

    def __setitem__(mut self, idx: Int, value: T):
        self = StoreOf(self, idx, value)

    def __len__(self) -> Int:
        return N

    def __bool__(self) -> Bool:
        return TruthOf(self)

    def __eq__(self, rhs: V) -> Bool:
        return EqualOf(self, rhs)

    def __ne__(self, rhs: V) -> Bool:
        return DifferentOf(self, rhs)

    def __contains__(self, value: T) -> Bool:
        return HasOf(self, value)

    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"[\")
        for i in range(N):
            if i > 0:
                writer._writeOne(\", \")
            writer._writeOne(self[i])
        writer._writeOne(\"]\")
"

/-- The struct of the vectors `v`. -/
def vectorDecl (v : VectorTy) : Option StructDecl :=
  let call (x fn : Name) : Name × Ty := (x, .struct ({ fn, self := v } : VectorCall).name)
  fromSource
    [("V", .struct v.name), ("T", .num v.lane), call "LaneOf" "lane", call "StoreOf" "store",
      call "TruthOf" "__bool__", call "EqualOf" "__eq__", call "DifferentOf" "__ne__", call "HasOf" "__contains__"]
    [("N", toString v.length)] vectorSource

/-- The types of vectors that the operation on them that `f` names gives or
takes, and those of tuples that it gives, or that the method `f` of a pointer
moves (`laneMove?`, `spreadMove?`). -/
def vectorStructs (f : Name) : List Name :=
  if let some (_, v) := laneMove? f then [v.name] else
  if let some s := spreadMove? f then (s.moved.ty :: s.given.map s.paramTy).filterMap fun
    | .struct s => some s
    | _ => none else
  ((vectorSig f).map fun sig => (sig.result :: sig.params.map (·.ty)).filterMap fun
    | .struct s => some s
    | _ => none).getD []

end MojoGrimoire.Parse
