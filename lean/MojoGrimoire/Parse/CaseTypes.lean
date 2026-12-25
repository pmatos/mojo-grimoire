import MojoGrimoire.Core.Pattern
import MojoGrimoire.Core.Optional
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Printable

/-!
The types with cases, `enum` and `union` (#1810).

Such a type is declared as a struct with fields that no program can name.
One says which case a value has, by its number, and each value that a case
of a `union` holds has a field of its own: a list of at most one element, as
an optional value has (`MojoGrimoire.Core.heldField`), which is empty when
the value has another case. So what a case holds is a place, as an element
of a list is, and dies with the value.

Each case is a static method that makes a value of it. An `enum` is copied
implicitly and compared by its case. A `union` can only be moved, unless it
declares a trait: it is then copied, compared or written by its case and
what that holds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A case of a type: its name, its number, and the types of the values that
it holds. -/
structure CaseShape where
  name : Name
  number : Nat
  held : List Ty

/-- The fields that hold the values of the case `c`, with their types. -/
def CaseShape.fields (c : CaseShape) : List (Name × Ty) := c.held.mapIdx fun i t => (caseField c.name i, t)

/-- The cases of the type `t` whose struct is `sd`, from the static methods
that make their values. -/
def caseShapes (t : CaseType) (sd : StructDecl) : List CaseShape :=
  t.cases.mapIdx fun k (c, _) =>
    let maker := sd.methods.find? fun fd => fd.name == c && isMakerBody fd.body
    ⟨c, k, maker.elim [] fun fd => fd.params.map (·.ty)⟩

/-- The place of the value in the field `f` of the value at `p`. -/
def heldAt (p : Place) (f : Name) : Place := .index (.field p f) (.int 0)

/-- Whether the value at `p` has the case numbered `k`. -/
def hasCase (p : Place) (k : Nat) : Expr := .binary .eq (.place (.field p tagField)) (.int k)

/-- The static method `fd` that makes a value of the case `c` of the struct
`sd`, named `self` in its own members, whose fields are those of all the `cases`. -/
def makerDecl (self : Name) (sd : StructDecl) (cases : List CaseShape) (c : CaseShape) (fd : FunDecl) : FunDecl :=
  let held := cases.flatMap fun d => d.fields.mapIdx fun i (_, t) =>
    Expr.list (.list t) (if d.number == c.number then
      ((fd.params[i]?).map fun p => Expr.transfer (.var p.name)).toList else [])
  let make := overloadName self (sd.earlierInits.length + 1)
  { fd with result := .struct self, body := [.ret (some (.call make (.int c.number :: held)))] }

/-- Whether the decorators of the type with cases `t` ask for a larger alignment
than its values have: that of the largest of the types that its cases hold, or
that of a byte for an `enum`. The type has room then that no case fills. -/
def hasRoom (prog : Program) (t : CaseType) (sd : StructDecl) : Bool :=
  match (prog.decorators.lookup t.name).bind alignmentOf with
  | none | some 1 => false
  | some n =>
    let table := structLayouts prog.structs prog.decorators
    let held := (caseShapes t sd).flatMap (·.held)
    !t.union || (held.mapM fun u => (typeLayout table u).map (·.layout.alignment.bytes)).any (·.all (· < n))

/-- The initializer of a type that declares none, which only a value of the
type itself fits: a program makes its values by their cases. -/
def noInitDecl (s : Name) : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct s⟩, ⟨.owned, "other", .struct s⟩], .noneType,
    [.assign (.var "self") (.transfer (.var "other"))], none, false⟩

/-- The struct `sd` of the type with cases `t`, with the fields that hold
its values, its initializer and what its cases run. A type with parameters is
`Self` in these, with its own parameters. -/
def StructDecl.withCases (prog : Program) (t : CaseType) (sd : StructDecl) : StructDecl :=
  let self := if (prog.generics.lookup sd.name).isSome || (prog.signatures.lookup sd.name).isSome then "Self" else sd.name
  let shapes := caseShapes t sd
  let makers := sd.methods.map fun fd =>
    match shapes.find? (·.name == fd.name) with
    | some c => if isMakerBody fd.body then
        let made := makerDecl self sd shapes c fd
        if t.union && hasRoom prog t sd then { made with body := .expr (.call (lacking "align") []) :: made.body } else made
      else fd
    | none => fd
  { sd with
    fields := (tagField, .int) :: shapes.flatMap fun c => c.fields.map fun (f, u) => (f, .list u)
    copying := if t.union then sd.copying else .implicit
    fieldwiseInit := true
    registerPassable := sd.registerPassable || !t.union
    init := some (sd.init.getD (noInitDecl self))
    methods := makers
    conformances := (sd.conformances ++ if t.union then [] else
      ["Copyable", "ImplicitlyCopyable", "Movable", "Equatable", "Hashable"]).eraseDups }

/-- The program `prog` with the struct of each of its types with cases
completed (`StructDecl.withCases`), and the declarations in their order. -/
def completeCases (prog : Program) : Program :=
  let shapeOf (sd : StructDecl) : Option CaseType := prog.cases.find? (·.name == sd.name)
  let structs := prog.structs.map fun sd => match shapeOf sd with
    | some t => StructDecl.withCases prog t sd
    | none => sd
  let order := prog.order.map fun
    | .struct i ms => .struct i (match prog.structs[i]?, structs[i]? with
      | some sd, some full => if (shapeOf sd).isNone then ms else
        (List.range full.fields.length).map .field ++ ms.filter (fun m => !(m matches .field _)) ++
          (if ms.contains .init then [] else [.init])
      | _, _ => ms)
    | d => d
  { prog with structs, order }

end MojoGrimoire.Parse
