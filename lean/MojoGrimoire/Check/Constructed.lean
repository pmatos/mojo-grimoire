import MojoGrimoire.Check.Change
import MojoGrimoire.Check.FnTypes

/-!
Assignment can give a call its destination as the place to build its
result. This includes the implicit move constructor. The result and the
arguments must respect the same list element lifetimes as other uses of
the places, including those reached through a reference.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The arguments among `args` that the parameters `params` take by
reference, not by value and not as `out`, the receiver of a method first. -/
def borrowingArgs (prog : Program) (params : List Param) (args : List Expr) : List Expr :=
  (params.zip args).filterMap fun (prm, a) =>
    if passedByValue prog prm || prm.conv == .out then none else some a

/-- When the right operand of a String sum borrows the destination
itself, the left must already overlap that storage. The origin of a
returned reference may be the enclosing owner, and stands for all of it
(`wholeOrigin`). As in other checks of exclusivity, shapes distinguish
fields and leave out index values. -/
def checkStringDestination (prog : Program) (p : Place) (dest : List Shape) : Expr → CheckM Unit
  | .withDrops e .. => checkStringDestination prog p dest e
  | .call f [left, right] => do
    unless stringOp f matches some .add do return
    let whole (ms : Shape) : Shape := (ms.1, wholeOrigin ms.2)
    let shared := dest.filter ((← refShapes prog right).map whole).contains
    if shared.isEmpty then return
    let sources := (← refShapes prog left).map whole
    if shared.any (fun d => !sources.any (shapesOverlap d)) then
      throw (CheckError.argumentExclusivity p)
  | _ => pure ()

/-- A call building its result in `p` may not change a list whose
element holds `p`, nor borrow it, even immutably, nor borrow from a list
that `p` holds. Its result is
built in place when it is generic (such as an element returned by a
list method) or is neither a reference nor passed by value. This
includes a struct initializer. `List[u](e)` takes `e` by `ref` (#103).
A call through a thin function takes its arguments by the conventions
of the function type. Its callee is passed by value.
The implicit move constructor takes the transferred place mutably
and builds its result in `p` (#158). An explicit copy `q.copy()` builds
its result in `p` and borrows `q`. Here a reference that a call returned
stands for its whole origin (`wholeOrigin`), as the compiler takes it.
A String sum whose left operand is `p` itself, by its shapes, appends to
`p` and borrows nothing against it (`checkStringDestination`).
A call that builds its result in place also changes each place that it
takes by `q^`, as an argument or as its receiver (#1272). Other calls
move those places without that (`changedArgs`). -/
def checkConstructed (prog : Program) (p : Place) (e : Expr) : CheckM Unit := do
  let builds (sig : Signature) := sig.origin.isNone && (sig.generic || !byValueIn prog sig.result)
  let changed ← match e with
    | .callValue (.fn ps r _) _ args =>
      if builds (fnSig ps r) then
        (· ++ consumedArgs (fnParamList ps) args) <$> changedArgs prog (fnParamList ps) args else pure []
    | .transfer q => pure [q]
    | .call f args => match callSig prog f with
      | .ok sig => if builds sig then
          (· ++ consumedArgs sig.params args) <$> changedArgs prog sig.params args else pure []
      | .error _ => pure []
    | .method q m args => do
      let t ← placeTy prog q
      let operands := builtOperands t m q args
      match methodSig prog t m args.length with
      | .ok sig =>
        let consumed := (sig.self.bind fun s => consumedReceiver s.conv q).toList ++
          consumedArgs sig.params args
        if builds sig then
          (· ++ consumed) <$> changedArgs prog (operands.1 sig) operands.2 else pure []
      | .error _ => pure []
    | .listInit u [a] => changedArgs prog [⟨.ref, "iterable", .list u⟩] [a]
    | _ => pure []
  let borrowed ← match e with
    | .callValue (.fn ps r _) _ args =>
      if builds (fnSig ps r) then pure (borrowingArgs prog (fnParamList ps) args) else pure []
    | .call f args => match callSig prog f with
      | .ok sig => if builds sig then pure (borrowingArgs prog sig.params args) else pure []
      | .error _ => pure []
    | .method q m args => match methodSig prog (← placeTy prog q) m args.length with
      | .ok sig => if builds sig then pure (borrowingArgs prog sig.allParams (.place q :: args)) else pure []
      | .error _ => pure []
    | .listInit _ [a] => pure [a]
    | .copy q => pure [.place q]
    | _ => pure []
  let whole (ms : Shape) : Shape := (ms.1, wholeOrigin ms.2)
  let dest := (← placeShapes prog p).map whole
  checkStringDestination prog p dest e
  for q in changed do
    for ms in ← placeShapes prog q do
      if dest.any (invalidates (whole ms)) then throw (CheckError.argumentExclusivity q)
  let appends ← match e with
    | .call f [left, _] =>
      if stringOp f matches some .add then do
        let sources := (← refShapes prog left).map whole
        pure (dest.all sources.contains)
      else pure false
    | _ => pure false
  let borrowed := if appends then [] else borrowed
  for a in borrowed do
    let located ← match a with
      | .place q | .transfer q => do pure ((← placeShapes prog q).map (q, ·))
      | _ => do pure ((← refShapes prog a).map ((← locsOf prog a).headD (.var ""), ·))
    for (m, ms) in located do
      let ms := whole ms
      if dest.any fun ts => invalidates ts ms || invalidates ms ts then
        throw (CheckError.argumentExclusivity m)

end MojoGrimoire.Check
