import MojoGrimoire.Parse.Unsettled
import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.Defaults
import MojoGrimoire.Parse.String
import MojoGrimoire.Parse.ReferenceArguments
import MojoGrimoire.Parse.VectorCalls
import MojoGrimoire.Parse.Implicit
import MojoGrimoire.Parse.ViewOperators
import MojoGrimoire.Core.TypeValue
import MojoGrimoire.Parse.ListCalls
import MojoGrimoire.Parse.UntypedOperands
import MojoGrimoire.Parse.MemberOperands
import MojoGrimoire.Parse.OperatorPlaces

/-!
Selection of a binary operation from its two inferred operands.
Keep the original literals for choosing each operand's expected type.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The operation `op`, `==` or `!=`, on the names of two types used as values:
whether they name the same type (#1597). A trait, a module and a generic type
without its parameters have no such comparison. -/
def typeComparison (prog : Program) (op : BinOp) (a b : Expr) : Option (Expr × Option Ty) := do
  let named (e : Expr) : Option Name := do
    let .call f [] := e | none
    let x ← typeValue? f
    guard (!isModuleName x && !isMemberValue x && !(findStruct prog x).any (·.trait) && !namesPreludeTrait prog x &&
      (openTypeValue? (.struct f)).isNone)
    pure x
  guard (op == .eq || op == .ne)
  pure (.bool (((← named a) == (← named b)) == (op == .eq)), some .bool)

/-- The combination of traits that `op`, an `&`, makes of the names of two of them used
as values, or of combinations, is a value too (#1596). -/
def joinedTraits (prog : Program) (op : BinOp) (a b : Expr) : Option (Expr × Option Ty) := do
  let traits (e : Expr) : Option Name := do
    let .call f [] := e | none
    let x ← typeValue? f
    guard ((x.splitOn " & ").all fun k => nameKind prog k == .trait)
    pure x
  guard (op == .bitAnd)
  let x := typeValueName ((← traits a) ++ " & " ++ (← traits b))
  pure (.call x [], some (.struct x))

/-- The operation `op` on two texts, one of them a view or a `StaticString`
(#1820), which every other operand of an operator on a text may be too. -/
def textBinary (op : BinOp) (a b : Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (op == .add || op == .mul || compares op)
  guard (viewsText a.2 || textTy a.2 && viewsText b.2)
  let b := given (if op == .mul then .int else .string) b
  return receiverCall a.2 (binaryMethod op) a.1 [b.1] (operator := true) (ts := [b.2])

/-- Whether the operand `r` is a place that may change, of another type than
the `mut` parameter `prm`: that takes the place itself, so no conversion
makes it fit (#2047). -/
def TyEnv.wrongReference (prog : Program) (env : TyEnv) (r : Expr × Option Ty) (prm : Param) : Bool :=
  prm.conv == .mutable && env.canPass prog r.1 prm && r.2.any (!MojoGrimoire.Check.sameShape · prm.ty)

/-- The call of the method `m` of the struct `s` that an operator makes (`operatorCall`),
of its copy that takes the place of the operator where an operand holds one and the
struct has such a copy (`operatorPlaces`). -/
def placedOperator (prog : Program) (s m : Name) (reflected : Bool) (args : List Expr) : Expr :=
  let held (e : Expr) : Option (Expr × List Expr) := match e with
    | .call f (x :: place) => if f.startsWith operandFunction then some (x, place) else none
    | _ => none
  match args.findSome? held with
  | some (_, place) =>
    if (findStruct prog s).any (·.methods.any (·.name == placedMethod m)) then
      .call (methodCallee s (placedMethod m) reflected) (args.map (fun e => ((held e).map (·.1)).getD e) ++ place)
    else operatorCall prog s m args reflected
  | none => operatorCall prog s m args reflected

/-- Whether an operator between values of the types `a` and `b` is one of vectors, if it is one of a vector: a
struct on the left calls its own method, and one on the right its reflected one, if that takes the vector (#2507). -/
def meetsVector (prog : Program) (op : BinOp) (a b : Option Ty) : Bool :=
  let ofProgram (t : Option Ty) := t.any fun t => t.lanes?.isNone && t matches .struct _
  let takes := fun fd : FunDecl => (otherParam fd).any fun p => a.any (fitsParam prog · p)
  !ofProgram a && !(ofProgram b && b.any fun t => (declaredMethods prog t (reflectedMethod op)).any takes)

/-- Short circuiting and ordinary operator resolution. A source
method takes priority over built-in arithmetic and comparisons when
it accepts the other operand. A String operation borrows both sides. -/
def TyEnv.binary (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr)
    (left right : Expr × Option Ty) : Expr × Option Ty :=
  if let some r := referenceOperand? op left right then r else
  let right := settledRight prog op left.2 right
  if let some r := unsettledRight? prog op left right <|> untypedRight? prog env op left b right then r else
  if let some r := textBinary op left right <|> foreignComparison op left right then r else
  if let some r := memberOperation prog op a b left right then r else
  let (left, right) := lengthOperands prog op left right
  let (left, right) := balanced op left right
  if let some r := typeComparison prog op left.1 right.1 <|> joinedTraits prog op left.1 right.1 then r else
  if let some r := optionalComparison prog op left right then r else
  if let some r := env.viewComparison prog op left right <|> env.listComparison prog op left right <|>
      env.pointerOperation prog op left right then r else
  let (a₀, ta) := left
  let (b₀, tb) := right
  if let some r := (if meetsVector prog op left.2 right.2 then vectorOperator op left right else none) <|>
      eitherOptional prog op left right then r else
  if op == .and || op == .or then
    if let some t := decidingTy ta tb then (.binary op a₀ b₀, some t)
    else (.binary op (toBool prog (borrowedTransfer a₀) ta) (toBool prog b₀ tb), some .bool)
  else
  -- Resolve the leaves once, but leave an open literal free to take
  -- its type from a candidate in either direction.
  let ta₀ := if a matches .list .unknown _ then none else ta
  let tb₀ := if b matches .list .unknown _ then none else tb
  let atA (t : Ty) := if a matches .list .unknown _ then env.retype prog t a₀ else left
  let atB (t : Ty) := if b matches .list .unknown _ then env.retype prog t b₀ else right
  -- For a list or array expectation, literalResult fixes the outer
  -- type before the elements matter. Retype them only after selection.
  let fits (e : Expr) (typed : Ty → Expr × Option Ty) (p : Param) :=
    (e matches .list .unknown _) && openLiteralTy p.ty != .unknown ||
      (typed p.ty).2.any (fitsParam prog · p) || (operandFor prog p (typed p.ty)).2 == some p.ty
  match chooseBinary prog env.resolved op ta₀ tb₀
    (fun p => !env.wrongReference prog left p && fits a₀ atA p) (fun p => !env.wrongReference prog right p && fits b₀ atB p)
    (env.canPass prog a₀) (env.canPass prog b₀)
    (fun s fd reflected => env.operatorTarget prog s fd reflected left right)
  with
  | some (s, fd, reflected) =>
    -- An operand with an error of its own is found before a method that
    -- a call by name resolves first, so it stands for the operation.
    if (ta.isNone || tb.isNone) && namedLookupOperators.contains fd.name &&
        (env.resolved.method prog s fd matches .error _) then
      if ta.isNone then left else right else
    let other := otherParam fd
    let prm := other.getD ⟨.read, "", .unknown⟩
    -- The receiver has its own type: only the other operand converts.
    let converted (r : Expr × Option Ty) := if env.wrongReference prog r prm then r.1 else (operandFor prog prm r).1
    let a' := if !reflected then a₀ else if a matches .list .. then literalArg prm (atA prm.ty).1 else converted left
    let b' := if reflected then b₀ else if b matches .list .. then literalArg prm (atB prm.ty).1 else converted right
    let m := fd.name
    let reads (q : Option Param) := q.any fun q => q.conv == .read || q.conv == .ref
    let sig := funSig fd true
    let (ra, rb) := if reflected then (reads other, reads sig.self)
      else (reads sig.self, reads other)
    (placedOperator prog s m reflected ([borrowedOperand op ra a', borrowedOperand op rb b'] ++
      defaultArgs prog (methodCallee s m) 2), some sig.result)
  | none =>
  if let some r := env.listOperation prog false op left right then r else
  if let some r := foldBinary op a₀ b₀ then r else
  if (literalNumber? a₀).isSome && (literalNumber? b₀).isSome then
    (.binary op a₀ b₀, some (binaryResult op ta))
  else
  -- The sum of two literals is the literal of their joined text, and
  -- an open list literal repeats text as an `Int` (#238).
  if let (.add, .str x, .str y) := (op, a₀, b₀) then (.str (x ++ y), some (.str (x ++ y))) else
  if textTy ta₀ && (op == .add || op == .mul || compares op) then
    let b' := if op == .mul then (given .int (atB .int)).1 else b₀
    let (e, r) := receiverCall ta₀ (binaryMethod op) a₀ [b'] (operator := true)
    (e, (StringOp.ofMethod (binaryMethod op)).bind (·.literalResult [ta₀, tb₀]) <|> r)
  else
  let before := compares op &&
    (env.heldCopy prog a && !(converts op tb₀ true &&
      tb₀.any (env.literalFit prog · a₀ == some true)) ||
    env.heldCopy prog b && !(converts op ta₀ &&
      ta₀.any (env.literalFit prog · b₀ == some false)))
  let (a', ta) := if a matches .list .. then
      let t := tb₀.getD .unknown
      if t.isNum && !((!compares op || env.heldCopy prog a) && env.literalFit prog t a₀ == some false) then
        atA t
      else if before then left
      else env.compared prog op tb₀ true left
    else (a₀, ta₀)
  -- A literal `[e]` of one `Int` on the left stays one: it is built once a
  -- getter on the right has been called (#1582).
  let a' := if (a matches .list .unknown [_]) && ta == some .int && !(a' matches .list ..) then
      .list .int [a'] else a'
  let b' := if b matches .list .. then
      if (ta.getD .unknown).isNum then (atB (ta.getD .unknown)).1
      else if before then (atB (match ta with
        | some t@(.list _) => if op == .eq || op == .ne then t else .unknown
        | _ => .unknown)).1
      else (env.compared prog op ta false right).1
    else b₀
  if let some r := env.sequenceComparison prog op (a', ta) (b', tb₀) then r else
  (.binary op (borrowedOperand op (seqTy ta) a') (borrowedOperand op (seqTy tb₀) b'),
    some (binaryResult op ta))

/-- The operation `a op b` with the left operand inferred as `left`; `infer` gives the right one where a type is
expected. -/
def TyEnv.operation (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr) (left : Expr × Option Ty)
    (infer : Ty → Expr × Option Ty) : Expr × Option Ty :=
  (env.openOperation? prog op left b infer).getD (env.binary prog op a b left (env.rightOperand prog op left.2 b infer))

/-- The unary operator `op` on the inferred operand `a'` of type `ta`: a
call of the method of a struct that declares it, `not` on what its
`__bool__` gives, and otherwise the operation (`foldUnary`). -/
def unaryCall (prog : Program) (op : UnOp) : Expr × Option Ty → Expr × Option Ty
  | (a', ta) =>
    if let some r := vectorUnary op (a', ta) then r else
    match declaredMethod prog ta (unaryMethod op), op with
    | some (s, fd), .neg | some (s, fd), .pos | some (s, fd), .invert =>
      (operatorCall prog s (unaryMethod op) [a'], some fd.result)
    | some (s, fd), .not =>
      let test := operatorCall prog s "__bool__" [a']
      if fd.result == .bool then (.unary .not test, some .bool)
      else (.unary .invert test,
        match invertTy prog fd.result with | .ok t => some t | .error _ => some .bool)
    | _, .invert => foldUnary op (borrowedTransfer a') ta
    | _, .not =>
      let test := if ta.any builtinTested then borrowedTransfer a' else a'
      (.unary .not (((literalTruth? a').map .bool).getD test), some .bool)
    | _, _ => foldUnary op a' ta

end MojoGrimoire.Parse
