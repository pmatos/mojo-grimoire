import MojoGrimoire.Check.SliceMisfit
import MojoGrimoire.Check.ArgOrder
import MojoGrimoire.Check.Ownership
import MojoGrimoire.Check.Operation
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Quick.Resolutions
import MojoGrimoire.Check.GenericIndex
import MojoGrimoire.Check.PointerUse

/-!
The type of an operand found from its form and from what the variables in
scope hold, before the operand is read. An operator or a call looks its
method up by this type (`MojoGrimoire.Check.Methods`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of what the call `e` of a function value gives, which the type of the
value says (#934). -/
def calledResult? : Expr → Option Ty
  | .callValue (.fn _ t _) .. => some t
  | .withDrops e .. => calledResult? e
  | _ => none

/-- The type suggested by the operand and the places it names, without
reading them. A literal with no type expected needs the same known type
for every element. Otherwise leave it to checking, which reports a
mismatch inside the literal first. -/
def operandTy (prog : Program) (e : Expr) : CheckM (Option Ty) :=
  tryCatch (formTy false e) fun _ => pure none
where
  /-- Range bounds, iterator arguments and String positions also use
  the result of a call through a function value or the builtin print. -/
  formTy (inArgument : Bool) : Expr → CheckM (Option Ty)
    | .int _ => pure (some .int)
    | .num x => pure (some (.num x.ty))
    | .bool _ => pure (some .bool)
    | .str s => pure (some (.str s))
    | .place p | .copy p | .transfer p => do pure (some (← placeTy prog p))
    | .callValue (.fn _ t effect) _ _ => pure (if inArgument || effect == .abiC then some t else none)
    | .call f args => do
      if (← findVar f).isSome then pure none
      else if inArgument && f == "print" && builtinPrint prog then pure (some .noneType)
      else if builtinRange prog f then pure (some (RangeType.ofArity args.length (← rangeElem args)).ty)
      else if builtinIteration prog f then
        let [a] := args | pure none
        pure ((← argumentTy a).bind (iterationResult f))
      else if stringLiteralCall f then
        let ts ← formTys inArgument args
        pure ((stringOp f).bind (·.literalResult ts) <|> declaredResult prog f)
      else settledResult prog (.call f args) (declaredResult prog f)
    | .method p m args => do
      settledResult prog (.method p m args)
        ((methodSig prog (← placeTy prog p) m args.length).toOption.map (·.result))
    | .unary .invert a => do pure ((← formTy inArgument a).bind fun t => (invertTy prog t).toOption)
    | .unary .neg a | .unary .pos a => do
      pure (some (((← formTy inArgument a).filter (· matches .num _)).getD .int))
    | .unary (.cast t) _ => pure (some (.num t))
    | .unary _ _ => pure (some .bool)
    | .binary op a b => do
      if op == .and || op == .or then
        let tb ← formTy inArgument b
        if !((tb.map textual).any testedSame) then return some .bool
        pure (decidingTy (← formTy inArgument a) tb <|> some .bool)
      else if computes op then pure (some (binaryResult op (← formTy inArgument a)))
      else pure (some .bool)
    | .list .unknown (e :: es) => do
      let u := (← formTy inArgument e).map textual
      pure (if ← sameTy inArgument u es then u.map (.array · (es.length + 1)) else none)
    | .list .int [_] => pure (some .int)
    | .list t@(.list _) _ | .list t@(.array ..) _ | .list t@(.listIter ..) _ | .list t@(.struct _) _ => pure (some t)
    | .listInit u _ => pure (some (.list u))
    | .withDrops e _ _ _ => formTy inArgument e
    | _ => pure none
  /-- Keep the argument context through nested operations. -/
  argumentTy (e : Expr) : CheckM (Option Ty) := tryCatch (formTy true e) fun _ => pure none
  /-- The first bound determines the range's scalar type. -/
  rangeElem : List Expr → CheckM Ty
    | .list .unknown es :: _ | .list .int es :: _ => rangeElem es
    | e :: _ => do
      if let .call f _ := e then
        if builtinRange prog f then return .int
      let first ← argumentTy e
      pure (first.filter (fun t => t == .bool || t.isNum) |>.getD .int)
    | [] => pure .int
  /-- Whether the form of each of `es` gives the type `u`, a literal
  `String` (`textual`). -/
  sameTy (inArgument : Bool) (u : Option Ty) : List Expr → CheckM Bool
    | [] => pure true
    | e :: es => do pure ((← formTy inArgument e).map textual == u && (← sameTy inArgument u es))
  /-- The types the forms of `es` give: the operands of a literal's
  operation, whose result may be a literal (`StringOp.literalResult`). -/
  formTys (inArgument : Bool) : List Expr → CheckM (List (Option Ty))
    | [] => pure []
    | e :: es => do pure ((← formTy inArgument e) :: (← formTys inArgument es))

end MojoGrimoire.Check
