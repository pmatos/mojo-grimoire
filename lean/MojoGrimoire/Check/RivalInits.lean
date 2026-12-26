import MojoGrimoire.Check.Places

/-!
Initializers beside those that copy or move a value (#1689).

`Copyable` gives a struct the initializer `__init__(out self, *, copy: Self)`, and
`Movable` the one with `deinit move: Self`, unless the struct writes them. One of the
struct's own that takes `copy` or `move` and more parameters, all with default values,
fits each call that these fit. So no call can choose between the two: neither `S(copy=a)`,
nor `var b = a^`, which moves the value of `a` by its initializer. A call by a method of a
trait, such as `a.copy()`, names the one that the trait asks for
(`tests/sweep/defaults/README.md`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The first parameter after the new value of an initializer of the struct `sd` that
is called with one argument named `x`, `copy` or `move`, though it has more
parameters, beside the one that copies or moves a value. -/
def rivalParam? (prog : Program) (sd : StructDecl) (x : Name) : Option Param := do
  guard (!sd.trait && !sd.archetype)
  guard (if x == "copy" then sd.copying != .none else !lacksBound prog (.struct sd.name) "Movable")
  (sd.earlierInits ++ sd.init.toList).zipIdx.findSome? fun (fd, i) => match fd.params.drop 1 with
    | p :: q :: ps => do
      guard (p.name == x && p.ty == .struct sd.name)
      let given := (prog.defaults.lookup (overloadName (sd.name ++ ".__init__") i)).getD []
      guard ((q :: ps).all fun q => (given.lookup q.name).isSome)
      pure p
    | _ => none

/-- Whether a move (`move`) or a copy (`copy`) of a value of the type `t` by its
initializer is an ambiguous call. -/
def ambiguousInit (prog : Program) (t : Ty) (x : Name) : Bool :=
  !prog.defaults.isEmpty && match t with
    | .struct s => (findStruct prog s).any fun sd => (rivalParam? prog sd x).isSome
    | _ => false

/-- The type of the variable `p`, or of a field of one, where variables have the types `env`. -/
def heldTy (prog : Program) (env : List (Name × Ty)) : Place → Option Ty
  | .var x => env.lookup x
  | .field p f => (heldTy prog env p).bind fun t => (fieldOf prog t f).toOption
  | _ => none

mutual
/-- Whether the statement `s` moves a value into a new place by an ambiguous call:
`var b = a^`, `b = a^` or `return a^`. The variables before it have the types `env`. -/
def movesTwice (prog : Program) (env : List (Name × Ty)) (s : Stmt) : Bool :=
  match s with
  | .decl _ _ (some (.transfer p)) | .assign _ (.transfer p) | .ret (some (.transfer p)) =>
    (heldTy prog env p).any (ambiguousInit prog · "move")
  | .ifElse _ a b => anyMovesTwice prog env a || anyMovesTwice prog env b
  | .whileLoop _ b => anyMovesTwice prog env b
  | _ => false

/-- `movesTwice` for some statement of the block `b`. -/
def anyMovesTwice (prog : Program) (env : List (Name × Ty)) (b : List Stmt) : Bool :=
  match b with
  | [] => false
  | s :: rest => movesTwice prog env s ||
    anyMovesTwice prog (if let .decl x t _ := s then (x, t) :: env else env) rest
end

/-- Rejects the function `fd` when its body moves a value by an ambiguous call. In an instance
of a generic function the value may be one of a type parameter, whose trait names the
initializer. -/
def checkMoves (prog : Program) (fd : FunDecl) : Except CheckError Unit := do
  if prog.defaults.isEmpty || !prog.structs.any (rivalParam? prog · "move" |>.isSome) then return
  if (fd.name.splitOn "__v").length > 1 then return
  if anyMovesTwice prog (fd.params.map fun p => (p.name, p.ty)) fd.body then throw (.ambiguousCall "__init__")

/-- Rejects the struct `sd` when an initializer that it does not write would copy or move a
field by an ambiguous call. -/
def checkFieldInits (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  if sd.trait || isAppliedName sd.name || prog.defaults.isEmpty then return
  let moves := sd.fieldwiseInit || !(sd.optsOut "Movable" || sd.moveInit.isSome)
  let copies := sd.copying != .none && sd.copyInit.isNone
  if sd.fields.any fun (_, t) => moves && ambiguousInit prog t "move" || copies && ambiguousInit prog t "copy" then
    throw (.ambiguousCall "__init__")

end MojoGrimoire.Check
