import MojoGrimoire.Elab.OperandDeaths

/-!
The operands of a call that only looks at pointers to any origin (#1822), as
`p == q` does: they keep nothing alive until the operation is done.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the operand `e` is itself a pointer to any origin, at which an operator only looks. -/
def looksOnly (ctx : Ctx) (e : Expr) : Bool :=
  match e with
  | .place p | .transfer p => ctx.sl.looksAt p
  | .temp x _ => ctx.sl.looksAt (.var x)
  | .method p m _ => movesPointer m && ctx.sl.looksAt p
  | .call f _ => (callSig ctx.prog f).toOption.any (pointsAnywhere ·.result)
  | _ => false

/-- The slots that the operands `es` of an operator use directly (`directArgs`). Comparing a pointer to any
origin is no use of what it may point to. -/
def comparedArgs (ctx : Ctx) (es : List Expr) (ms : List Bool) : List (List Place × Bool) :=
  directArgs ctx (es.filter (!looksOnly ctx ·)) ((es.zip ms).filterMap fun (e, m) => if looksOnly ctx e then none else some m)

/-- The slots that the arguments `args` of a call of the method `m` of `p` use directly: those of an operator's
operands where the method only looks at pointers to any origin (`Slots.looksWith`). -/
def methodArgs (ctx : Ctx) (p : Place) (m : Name) (args : List Expr) (ms : List Bool) : List (List Place × Bool) :=
  if ctx.sl.looksWith p m then comparedArgs ctx args ms else directArgs ctx args ms

end MojoGrimoire.Elab
