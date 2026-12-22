import MojoGrimoire.Elab.CallPlan
import MojoGrimoire.Elab.LoadUses
import MojoGrimoire.Elab.Operations
import MojoGrimoire.Elab.Temps

/-!
The values that `print` and a `return` evaluate, and the helpers that a
return and an assignment share: the operands of `print`, the value of a
`return`, and the operands that the operation at the top reads by
reference.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Elaborates the operands `es`, the last of the operands `args` of
`print`, given the slots `atLoad` live once `print` has read them, but
those of its subscripts. `print` reads its operands once every operand is
evaluated, and a place operand lives until it is done. A subscript that
Mojo reads late calls its getter then, so what the getter last uses dies
right after it, before `print` writes, and lives until then. A literal is
built then too, but its elements are evaluated in turn (`elabLate`). -/
def elabPrintOps (ctx : Ctx) (args : List Expr) (atLoad : List Place) : List Expr → List Expr
  | [] => []
  | e :: rest =>
    let late := isGetter ctx.prog e
    let before := args.take (args.length - rest.length - 1)
    let earlier := (before.map fun x => literalReads ctx x).flatten
    let later := (rest.map fun x => literalReads ctx x).flatten
    let others := if late then later else union earlier later
    let live := union (union atLoad (placeUses ctx ((if late then rest else args).filter (isGetter ctx.prog))))
      others
    let held := union (union (placeUses ctx (before.filter (isGetter ctx.prog))) earlier) later
    let r := if late then (elabLate ctx e live (union held (usesList ctx.sl rest))).out
      else if wrapLiteral e then
        (elabLate ctx e (union atLoad (laterLoadUses ctx e rest)) (union held (usesList ctx.sl rest))).out
      else (elabExpr ctx false e (union live (usesList ctx.sl rest))).out
    r :: elabPrintOps ctx args atLoad rest

/-- Elaborates the operands `args` of `print`, given the slots live after
it (`elabPrintOps`). What the reference that a late getter returns points
into lives until `print` has written, as a place operand does. -/
def elabPrintArgs (ctx : Ctx) (args : List Expr) (after : List Place) : List Expr :=
  let keeps := ((args.filter (isGetter ctx.prog)).map (getterKeeps ctx)).flatten
  elabPrintOps ctx args
    (union after (union keeps (placeUses ctx (args.filter (!isGetter ctx.prog ·))))) args

/-- Whether a copy of a value of type `t` copies its bits, given the
structs `known` whose copies do: an `Int`, a `Bool`, a function value,
`None`, an array of such values, or one of those structs. A `String` or a
list copies its allocation. -/
def bitCopyType (known : List Name) : Ty → Bool
  | .num _ | .bool | .fn .. | .noneType => true
  | .struct s => known.contains s
  | .array t _ => bitCopyType known t
  | _ => false

/-- The structs whose copies copy their bits: those with no copy
initializer of their own (`StructDecl.copyInit`) whose fields all do
(`bitCopyType`), whatever their destructors, found by iteration as
`trivialStructs` finds its structs. -/
def bitCopyStructs (decls : List StructDecl) : List Name :=
  collect decls.length []
where
  collect : Nat → List Name → List Name
    | 0, known => known
    | n + 1, known =>
      let next := decls.filterMap fun sd =>
        if sd.copyInit.isNone && sd.fields.all (bitCopyType known ·.2) then some sd.name else none
      if next == known then known else collect n next

/-- Whether a copy of a value of type `t` is a bit copy that a last use
makes rather than moving the value: a struct that is not register-passable
and whose copy copies its bits (`bitCopyStructs`), such as one of `Int`
fields, or of fields of such structs, destructors or not (#1592, #1594).
Any other variable moves at its last use. -/
def bitCopied (prog : Program) : Ty → Bool
  | .struct s => (dataStruct prog s).any fun sd =>
      !passedInRegisters sd && bitCopyType (bitCopyStructs prog.structs) (.struct s)
  | _ => false

/-- Whether `return p` copies the variable `p` and destroys it once it is
read (`bitCopied`). -/
def copiedVar (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  p matches .var _ && (placeTyOf prog env p).any (bitCopied prog)

/-- Elaborates the value `e` of a `return`. A call that returns a reference
is read once it is done, so the values it points into that the function
owns live until then, and die then in the order of `owned`. The inner
`withDrops` makes the call one operand, so that they die after it is read,
not before it is made. A subscript read late keeps only what its getter's
reference points into: its getter destroys what else it last uses. The
`mut` parameters live on, for the caller (`Slots.kept`), but the `self` of
an initializer, which the value replaces: it dies at its last use in the
value, as the old value of an assignment does (`Slots.atReturn`, #673). A field of a
parameter that dies field by field, read directly or through a reference,
is copied, and the field dies once it is read (#842), as a variable does
whose copy is a bit copy (`copiedVar`, #1592). -/
def elabReturn (ctx : Ctx) (e : Expr) : Expr :=
  let kept := ctx.sl.atReturn (some e)
  match e, diff (opKeep ctx e) kept with
  | .place p, _ =>
    let q := (elabPlace ctx p kept false).1
    let dies := diff (outerOnly (ctx.owned.filter fun s =>
      (ctx.sl.of p).contains s && (copiedVar ctx.prog ctx.env p && !ctx.sl.refResult || (ctx.sl.fieldwise.lookup (splitPlace s).1).isSome))) kept
    if dies.isEmpty then .place q else .withDrops (.place q) [] [] dies
  | e, keep =>
    let e' := (elabExpr (ctx.valueOf e) false e (union keep kept)).out
    if keep.isEmpty then e' else .withDrops (.withDrops e' [] [] []) keep [] []

/-- The operands among `es` that are not passed by value, as `ms` says. -/
def refOperands : List Expr → List Bool → List Expr
  | [], _ => []
  | e :: es, ms => (if ms.headD false then [] else [e]) ++ refOperands es ms.tail

end MojoGrimoire.Elab
