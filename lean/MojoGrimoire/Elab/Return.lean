import MojoGrimoire.Elab.Operands
import MojoGrimoire.Elab.Operations
import MojoGrimoire.Elab.Temps

/-!
The values that `print` and a `return` evaluate, and the helpers that a
return and an assignment share: the operands of `print`, the value of a
`return`, the slots a call takes by reference, the destruction an operation
adds before it is performed, and the slot a returned reference may point
into.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Elaborates the operands `es`, the last of the operands `args` of
`print`, given the slots `atLoad` live once `print` has read them, but
those of its subscripts. `print` reads its operands once every operand is
evaluated, and a place operand lives until it is done. A subscript that
Mojo reads late calls its getter then, so what the getter last uses dies
right after it, before `print` writes, and lives until then. -/
def elabPrintOps (ctx : Ctx) (args : List Expr) (atLoad : List Place) : List Expr → List Expr
  | [] => []
  | e :: rest =>
    let late := isGetter ctx.prog e
    let before := args.take (args.length - rest.length - 1)
    let earlier := (before.map fun x => literalReads ctx x).flatten
    let later := (rest.map fun x => literalReads ctx x).flatten
    let others := union earlier later
    let live := union (union atLoad (placeUses ctx ((if late then rest else args).filter (isGetter ctx.prog))))
      others
    let held := union (union (placeUses ctx (before.filter (isGetter ctx.prog))) earlier) later
    let r := if late then (elabLate ctx e live (union held (usesList ctx.sl rest))).out
      else (elabExpr ctx false e (if wrapLiteral e then
        union atLoad (laterLoadUses ctx e rest) else union live (usesList ctx.sl rest))).out
    r :: elabPrintOps ctx args atLoad rest

/-- Elaborates the operands `args` of `print`, given the slots live after
it (`elabPrintOps`). -/
def elabPrintArgs (ctx : Ctx) (args : List Expr) (after : List Place) : List Expr :=
  elabPrintOps ctx args (union after (placeUses ctx (args.filter (!isGetter ctx.prog ·)))) args

/-- Elaborates the value `e` of a `return`. A call that returns a reference
is read once it is done, so the values it points into that the function
owns live until then, and die then in the order of `owned`. The inner
`withDrops` makes the call one operand, so that they die after it is read,
not before it is made. A subscript read late keeps only what its getter's
reference points into: its getter destroys what else it last uses. The
`mut` parameters live on, for the caller (`Slots.kept`). -/
def elabReturn (ctx : Ctx) (e : Expr) : Expr :=
  match e, diff (opKeep ctx e) ctx.sl.kept with
  | .place p, _ => .place (elabPlace ctx p ctx.sl.kept false).1
  | e, keep =>
    let e' := (elabExpr ctx false e (union keep ctx.sl.kept)).out
    if keep.isEmpty then e' else .withDrops (.withDrops e' [] [] []) keep [] []

/-- The slots that a call of the signature `sig` takes by reference, given
its arguments `args`, the receiver of a method first: those of the places
among them and of the references they return. -/
def byRefOf (ctx : Ctx) (sig : Signature) (args : List Expr) : List Place :=
  ((directArgs ctx args (sig.allParams.map (passedByValue ctx.prog))).filter (!·.2)).foldl
    (fun acc d => union acc d.1) []

/-- The operation `e`, which destroys the value in the place `p` too once
its operands are read, the last of what dies then. -/
def addPre (e : Expr) (p : Place) : Expr :=
  match e with
  | .withDrops x pre early post => .withDrops x (pre ++ [p]) early post
  | e => .withDrops e [p] [] []

/-- The elaboration `e'` of the value `e` of an assignment to the place `p`.
When `p` is a reference bound with `ref`, and `e` calls a function, a
method or an initializer that returns a value that is dropped, the compiler
builds that value in place: the value that `p` points to dies once the
call's operands are read, before it runs, the last of what dies then
(#251). It dies when the new value is stored when the call takes it by
reference, returns a reference, or `e` is no call. -/
def throughRef (ctx : Ctx) (p : Place) (e e' : Expr) : Expr :=
  match p with
  | .var x =>
    match ctx.sl.aliases.lookup x, refCallee ctx.prog ctx.env e with
    | some os, some (sig, args) =>
      if sig.origin.isNone && needsDrop sig.result && !(byRefOf ctx sig args).any os.contains then
        addPre e' p
      else e'
    | _, _ => e'
  | _ => e'

/-- The operands among `es` that are not passed by value, as `ms` says. -/
def refOperands : List Expr → List Bool → List Expr
  | [], _ => []
  | e :: es, ms => (if ms.headD false then [] else [e]) ++ refOperands es ms.tail

end MojoGrimoire.Elab
