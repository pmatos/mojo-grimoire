import MojoGrimoire.Check.Env

/-!
The order in which an operation reads its operands once all of them are
evaluated. `Interp.Operand.rank` and `Elab.loadRank` state the same order,
and a change of one needs the others.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A late getter, including one loaded while building a literal. -/
def getterOperand (prog : Program) : Expr → Bool
  | .call f _ | .withDrops (.call f _) _ _ _ => lateGetter prog f
  | .list _ es | .withDrops (.list _ es) _ _ _ => es.any (getterOperand prog)
  | _ => false

/-- A literal that is built when its operation reads its operands. A literal
`[e]` of one `Int` is read as `e` is. -/
def literalOperand : Expr → Bool
  | .list .int [_] | .withDrops (.list .int _) _ _ _ => false
  | .list .. | .withDrops (.list ..) _ _ _ => true
  | _ => false

/-- The order of explicit operand loads. Fieldwise construction copies struct
fields first. Ordinary calls copy `var` arguments first. Both then load their
pending getters and build their literals, in operand order, followed by the
remaining operands. -/
inductive LoadOrder where
  | source (moves : List Place) | getters | binary
  | arguments (params : List Param) (fieldwise : Bool)

/-- The parameter of a pending operand when it is a call argument. -/
def LoadOrder.param : LoadOrder → Nat → Option Param
  | .arguments ps _, i => ps[i]?
  | _, _ => none

/-- The priority of a pending operand. A one-element literal of `Int`
borrowed by a call retains its inner operand until argument loading. -/
def LoadOrder.rank (order : LoadOrder) (prog : Program) (i : Nat) (e : Expr) : Nat :=
  match order with
  | .source _ => 0
  | .getters | .binary => if getterOperand prog e || literalOperand e then 1 else 2
  | .arguments ps fieldwise =>
    let p := ps[i]?
    let scalar := !fieldwise && p.any (·.conv != .owned)
    let operand := match e with
      | .list .int [a] | .temp _ (.list .int [a]) => if scalar then a else e
      | _ => e
    if getterOperand prog operand || literalOperand operand then 1
    else if p.any (fun prm => if fieldwise then prm.ty matches .struct _ else prm.conv == .owned) then 0
    else 2

/-- The pending-argument order of a named call, including fieldwise construction. -/
def callLoadOrder (prog : Program) (callee : Name) (ps : List Param) : LoadOrder :=
  .arguments ps ((findStruct prog callee).any fun sd => sd.init.isNone)

end MojoGrimoire.Check
