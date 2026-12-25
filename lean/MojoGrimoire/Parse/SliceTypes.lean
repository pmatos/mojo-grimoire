import MojoGrimoire.Core.Slice
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.OptionalTypes
import MojoGrimoire.Parse.Slices
import MojoGrimoire.Check.Env

/-!
The type `Slice` of the prelude (#1225).

A `Slice` holds the three parts of a slice, each an `Optional[Int]`. It is a
struct that the program declares when it uses one, as a type of tuples is,
under a name that no program can write. The getter of a struct that takes a
`Slice` is what `p[a:b:c]` calls, and a list indexed by one gives a list of
copies. `slice(…)` makes a `Slice` too.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the parts of a `Slice`. -/
def slicePartTy : Ty := .struct (optionalName "Int")

/-- The type `Slice`. -/
def sliceTy : Ty := .struct sliceTyName

/-- The parts `ps` of a new `Slice`, inferred with nothing expected of them:
each is `None`, an `Int` or an `Optional[Int]`. A `Slice` of a start and an
end takes two `Int`s, and `slice(e)` only its end. `none` when they fit no
initializer. -/
def sliceParts (f : Name) (ps : List (Expr × Option Ty)) : Option (List Expr) :=
  let part := fun (r : Expr × Option Ty) => do
    let (e, t) ← wrapped slicePartTy .int r
    guard (t == some slicePartTy && !(r.1 matches .list .unknown _))
    pure e
  let empty := holding slicePartTy .int []
  let int := fun (r : Expr × Option Ty) => r.2 == some .int
  match ps with
  | [_, _, _] => ps.mapM part
  | [a, b] => if int a && int b then do pure [← part a, ← part b, empty] else none
  | [b] => if f == "slice" && int b then do pure [empty, ← part b, empty] else none
  | _ => none

/-- The call `Slice(…)` or `slice(…)` of the prelude, or that a written slice
is (`sliceMaker`), with the inferred arguments. One whose argument has no
type is left for the checker to type first. A written slice with a part that is no
number fits no parameter. -/
def sliceCreation (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == sliceMaker || (f == "Slice" || f == "slice") && builtinName prog f)
  let es := args.get
  match sliceParts f es with
  | some ps => some (.call sliceTyName ps, some sliceTy)
  | none =>
    some (if f == sliceMaker then
        if es.any (·.1 matches .list .unknown _) then (.call (noMatchName "Slice") (es.map Prod.fst), none) else
        if es.any (·.2.isNone) then (.call sliceTyName (es.map Prod.fst), some sliceTy) else (.call noneCall [], some .noneType)
      else (.call (noMatchName "Slice") (es.map Prod.fst), none))

/-- The written parts of the slice `s`, which `args` gives, as the three
arguments of a `Slice`, `None` for one that is not written. -/
def sliceArgs {α : Type} (absent : α) (s : Slice) (args : List α) : List α :=
  let rec go : List SlicePart → List α → List α
    | [], _ => []
    | .absent :: ps, as => absent :: go ps as
    | _ :: ps, a :: as => a :: go ps as
    | _ :: ps, [] => absent :: go ps []
  go s.parts args

/-- The type of what `Slice.indices` gives. -/
def sliceIndicesName : Name := tupleName ["Int", "Int", "Int"]

/-- The method `indices` of `Slice` (#2047): the start, the end and the step of the slice
of a value of the length `length`. A start or an end below 0 counts from the end, and
one that is outside the value is the nearest that is not. -/
def sliceIndicesSource : String := "
struct Of:
    def indices(self, length: Int) -> Parts:
        var step = self.step.or_else(1)
        var low = 0
        var high = length
        if step < 0:
            low = -1
            high = length - 1
        var start = low
        var stop = high
        if step < 0:
            start = high
            stop = low
        if self.start:
            start = self.start.value()
            if start < 0:
                start += length
            start = max(low, min(start, high))
        if self.end:
            stop = self.end.value()
            if stop < 0:
                stop += length
            stop = max(low, min(stop, high))
        return (start, stop, step)
"

/-- The members of the struct `Slice`: it is written as its call is, and two
are equal when their parts are. Its source is read only for a program that uses it. -/
def sliceDecl : Thunk StructDecl := .mk fun _ =>
  let s := sliceTyName
  let fields := ["start", "end", "step"]
  let part (x f : Name) : Expr := .place (.field (.var x) f)
  let compare (m : Name) (found last : Bool) : FunDecl :=
    ⟨m, [⟨.read, "self", .struct s⟩, ⟨.read, "other", .struct s⟩], .bool,
      fields.map (fun f => Stmt.ifElse (.binary .ne (part "self" f) (part "other" f)) [.ret (some (.bool found))] []) ++
        [.ret (some (.bool last))], none, false⟩
  let writer : FunDecl := ⟨"write_to", [⟨.read, "self", .struct s⟩, ⟨.mutable, "writer", .struct writerName⟩], .noneType,
    writeParts [.str "Slice(", part "self" "start", .str ", ", part "self" "end", .str ", ", part "self" "step",
      .str ")"], none, false⟩
  { name := s, fields := fields.map (·, slicePartTy), copying := .implicit, fieldwiseInit := true
    init := none, deinit := none
    methods := [writer, compare "__eq__" false true, compare "__ne__" true false] ++
      ((fromSource [("Of", .struct s), ("Parts", .struct sliceIndicesName)] [] sliceIndicesSource).map (·.methods)).getD []
    conformances := ["Movable", "Deinitable", "Writable", "Equatable"] }

/-- The program `prog` with the struct `Slice` after its own (`sliceDecl`). -/
def declareSlice (prog : Program) : Program :=
  let s := sliceDecl.get
  { prog with
    structs := prog.structs ++ [s]
    order := if prog.order.isEmpty then [] else prog.order ++ [.struct prog.structs.length s.defaultMembers] }

end MojoGrimoire.Parse
