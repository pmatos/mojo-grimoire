import MojoGrimoire.Check.Change
import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Check.ShownSteps

/-!
Assignment can give a call its destination as the place to build its
result. This includes the implicit move constructor. The result and the
arguments must respect the same list element lifetimes as other uses of
the places, including those reached through a reference.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the call `e` gives a view. -/
def givesView (prog : Program) : Expr → CheckM Bool
  | .withDrops e .. => givesView prog e
  | .call f _ => pure ((callSig prog f).toOption.any (isView ·.result))
  | .method q m args => do
    pure ((methodSig prog (← placeTy prog q) m args.length).toOption.any (isView ·.result))
  | _ => pure false

/-- The arguments among `args` that the parameters `params` take by
reference, not by value and not as `out`, the receiver of a method first.
A view is one: it refers to the elements or the text that it views. -/
def borrowingArgs (prog : Program) (params : List Param) (args : List Expr) : List Expr :=
  (params.zip args).filterMap fun (prm, a) =>
    if (passedByValue prog prm && !isView prm.ty) || prm.conv == .out then none else some a

/-- The arguments among `args` that the parameters `params` take as they
are, by reference and to read. When one of them is the destination of the
call, or holds it, the result is built elsewhere and then moved. -/
def wholeArgs (prog : Program) (params : List Param) (args : List Expr) : List Expr :=
  (params.zip args).filterMap fun (prm, a) =>
    if passedByValue prog prm || prm.conv != .read || isView prm.ty then none else some a

/-- The arguments `args` of a call of `f` as it takes them: an operation on a
text takes its first operand as a `String` and each other text as a view of
it. The function `ascii` takes only a view, and `format` its arguments as they
are (#1820). -/
def textOperands (prog : Program) (f : Name) (args : List Expr) : List Expr :=
  match stringOp f, callSig prog f with
  | some (.format _), _ => args
  | some op, .ok sig =>
    let first := if op matches .text .ascii then 0 else 1
    ((sig.params.zip args).zipIdx).map fun ((p, a), i) =>
      if i ≥ first && p.ty == .string then .call (stringCallee wholeText) [a] else a
  | _, _ => args

/-- The arguments `args` of a call of `f` that it writes, `String(…)`, all of
which it takes by reference; none for another callee. -/
def writtenArgs (prog : Program) (f : Name) (args : List Expr) : List Expr :=
  if f == "String" && builtinName prog f then args else []

/-- The shapes of what the operand `a` refers to: those of the places that it
is taken from, or of what a view shows of them (`viewShapes`). -/
def operandShapes (prog : Program) (a : Expr) : CheckM (List Shape) := do
  let shapes ← refShapes prog a
  if ← givesView prog a then viewShapes prog a shapes else pure shapes

/-- Whether the call `e` can raise: a function, an initializer, a method of
a struct or an operation on a text. The result of such a call is built
elsewhere, and moved once the call has not raised. -/
def callCanRaise (prog : Program) : Expr → CheckM Bool
  | .withDrops e .. => callCanRaise prog e
  | .callValue t@(.fn ..) .. => pure t.callRaises
  | .call f _ => pure <| match stringOp f, calleeStruct prog f with
    | some op, _ => op.raises (stringLiteralCall f)
    | none, some sd => sd.init.any (·.raises)
    | none, none => (findCallee prog f).any (·.raises)
  | .method q m _ => do
    let .struct s ← placeTy prog q | pure false
    pure (((findStruct prog s).bind (findMethod · m)).any (·.raises))
  | _ => pure false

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
    let shared := dest.filter ((← operandShapes prog right).map whole).contains
    if shared.isEmpty then return
    let sources := (← operandShapes prog left).map whole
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
A view that is an argument borrows what it views (#1820). The result is not
built in place, and an argument may borrow from `p`, when the call can raise
(`callCanRaise`) or takes `p`, or what holds it, as an argument of its own
(`wholeArgs`).
A call that builds its result in place also changes each place that it
takes by `q^`, as an argument or as its receiver (#1272), and a list literal
each that is an element of it (#1303). Other calls move those places without
that (`changedArgs`). -/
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
    | .list _ es => pure (es.filterMap fun | .transfer q => some q | _ => none)
    | .listInit u [a] => changedArgs prog [⟨.ref, "iterable", .list u⟩] [a]
    | _ => pure []
  let borrowed ← match e with
    | .callValue (.fn ps r _) _ args =>
      if builds (fnSig ps r) then pure (borrowingArgs prog (fnParamList ps) args) else pure []
    | .call f args => match callSig prog f with
      | .ok sig => if builds sig then pure (borrowingArgs prog sig.params (textOperands prog f args)) else pure []
      | .error _ => pure (writtenArgs prog f args)
    | .method q m args => match methodSig prog (← placeTy prog q) m args.length with
      | .ok sig => if builds sig then pure (borrowingArgs prog sig.allParams (.place q :: args)) else pure []
      | .error _ => pure []
    | .listInit _ [a] => pure [a]
    | .copy q => pure [.place q]
    | _ => pure []
  let wholes ← match e with
    | .callValue (.fn ps _ _) _ args => pure (wholeArgs prog (fnParamList ps) args)
    | .call f args => match callSig prog f with
      | .ok sig => match stringOp f with
        -- Only the first operand of an operation on a text is taken whole.
        | some (.text .ascii) => pure []
        | some _ => pure (wholeArgs prog (sig.params.take 1) args)
        | none => pure (wholeArgs prog sig.params args)
      | .error _ => do
        let read ← (writtenArgs prog f args).filterM fun
          | .place q => do pure (!isView (← placeTy prog q))
          | a => do pure (!(← givesView prog a))
        pure read
    | .method q m args => match methodSig prog (← placeTy prog q) m args.length with
      | .ok sig => pure (wholeArgs prog sig.allParams (.place q :: args))
      | .error _ => pure []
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
        let sources := (← operandShapes prog left).map whole
        pure (dest.all sources.contains)
      else pure false
    | _ => pure false
  let holds ← wholes.anyM fun a => do
    pure ((← refShapes prog a).any fun s => dest.any fun d => (whole s).1 == d.1 && (whole s).2.isPrefixOf d.2 && !invalidates (whole s) d)
  let borrowed := if appends || holds || (← callCanRaise prog e) then [] else borrowed
  for a in borrowed do
    let located ← match a with
      | .place q | .transfer q => do pure ((← placeShapes prog q).map (q, ·))
      | _ => do pure ((← operandShapes prog a).map ((← locsOf prog a).headD (.var ""), ·))
    for (m, ms) in located do
      let ms := whole ms
      if dest.any fun ts => invalidates ts ms || invalidates ms ts then
        throw (CheckError.argumentExclusivity m)

end MojoGrimoire.Check
