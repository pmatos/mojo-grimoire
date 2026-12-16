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

/-- Elaborates the value `e` of a `return`. A call that returns a reference
is read once it is done, so the values it points into that the function
owns live until then, and die then in the order of `owned`. The inner
`withDrops` makes the call one operand, so that they die after it is read,
not before it is made. A subscript read late keeps only what its getter's
reference points into: its getter destroys what else it last uses. The
`mut` parameters live on, for the caller (`Slots.kept`). A field of a
parameter that dies field by field, read directly or through a reference,
is copied, and the field dies once it is read (#842). -/
def elabReturn (ctx : Ctx) (e : Expr) : Expr :=
  match e, diff (opKeep ctx e) ctx.sl.kept with
  | .place p, _ =>
    let q := (elabPlace ctx p ctx.sl.kept false).1
    let dies := diff (outerOnly (ctx.owned.filter fun s =>
      (ctx.sl.of p).contains s && (ctx.sl.fieldwise.lookup (splitPlace s).1).isSome)) ctx.sl.kept
    if dies.isEmpty then .place q else .withDrops (.place q) [] [] dies
  | e, keep =>
    let e' := (elabExpr (ctx.valueOf e) false e (union keep ctx.sl.kept)).out
    if keep.isEmpty then e' else .withDrops (.withDrops e' [] [] []) keep [] []

/-- The operands among `es` that are not passed by value, as `ms` says. -/
def refOperands : List Expr → List Bool → List Expr
  | [], _ => []
  | e :: es, ms => (if ms.headD false then [] else [e]) ++ refOperands es ms.tail

end MojoGrimoire.Elab
