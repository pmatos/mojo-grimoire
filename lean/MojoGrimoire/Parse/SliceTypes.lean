import MojoGrimoire.Core.Slice
import MojoGrimoire.Parse.OptionalTypes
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

/-- The callee of the `Slice` that the parts of a written slice make, which
no variable hides. -/
def sliceMaker : Name := "$slice"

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
type is left for the checker to type first. -/
def sliceCreation (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == sliceMaker || (f == "Slice" || f == "slice") && builtinName prog f)
  let es := args.get
  match sliceParts f es with
  | some ps => some (.call sliceTyName ps, some sliceTy)
  | none => some (.call (noMatchName "Slice") (es.map Prod.fst), none)

/-- The written parts of the slice `s`, which `args` gives, as the three
arguments of a `Slice`, `None` for one that is not written. -/
def sliceArgs {α : Type} (absent : α) (s : Slice) (args : List α) : List α :=
  let rec go : List SlicePart → List α → List α
    | [], _ => []
    | .absent :: ps, as => absent :: go ps as
    | _ :: ps, a :: as => a :: go ps as
    | _ :: ps, [] => absent :: go ps []
  go s.parts args

/-- The members of the struct `Slice`: it is written as its call is, and two
are equal when their parts are. -/
def sliceDecl : StructDecl :=
  let s := sliceTyName
  let fields := ["start", "end", "step"]
  let part (x f : Name) : Expr := .place (.field (.var x) f)
  let compare (m : Name) (found last : Bool) : FunDecl :=
    ⟨m, [⟨.read, "self", .struct s⟩, ⟨.read, "other", .struct s⟩], .bool,
      fields.map (fun f => Stmt.ifElse (.binary .ne (part "self" f) (part "other" f)) [.ret (some (.bool found))] []) ++
        [.ret (some (.bool last))], none, false⟩
  let writer : FunDecl := ⟨"write_to", [⟨.read, "self", .struct s⟩, ⟨.mutable, "w", .string⟩], .noneType,
    [.expr (.method (.var "w") "write" [.str "Slice(", part "self" "start", .str ", ", part "self" "end",
      .str ", ", part "self" "step", .str ")"])], none, false⟩
  { name := s, fields := fields.map (·, slicePartTy), copying := .implicit, fieldwiseInit := true
    init := none, deinit := none
    methods := [writer, compare "__eq__" false true, compare "__ne__" true false]
    conformances := ["Movable", "Deinitable", "Writable", "Equatable"] }

end MojoGrimoire.Parse
