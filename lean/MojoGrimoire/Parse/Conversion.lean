import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Core.Pack
import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.String
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.OptionalValues
import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.Initializers
import MojoGrimoire.Parse.SliceTypes
import MojoGrimoire.Parse.AssertCalls
import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.ReferenceArguments
import MojoGrimoire.Parse.TextFunctions
import MojoGrimoire.Parse.TextIters
import MojoGrimoire.Parse.TypeConstants
import MojoGrimoire.Check.Generics
import MojoGrimoire.Parse.UnsettledArguments

/-!
The conversions that a program writes as calls of a type: `T(x)` for a
number type `T`, `Bool(x)` and `String(x)` (#1331, #238).

`T(x)` of a number or a `Bool` gives its value wrapped or rounded to `T`,
and of a literal of a number it is a constant. `T()` is zero. `Bool` of a number is a value too, not a test that the compiler
knows. A list literal
of one value converts as the value does (`valueOfList`). A struct that conforms
to `Intable` is converted by its `__int__`, to `Float64` by its
`__float__` when it conforms to `Floatable`, and to `Bool` by its
`__bool__` when it conforms to `Boolable`. No other value converts to a
number type, but the text that `Int` reads. The bounds of a number type,
`T.MIN` and `T.MAX`, are constants too (`TyEnv.typeMember`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call `NoneType()` or `NoneType(None)` of the type of the library (#1907). No other
argument makes one. -/
def noneConversion? (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (f == "NoneType" && builtinName prog f)
  match args.get with
  | [] => pure (.call noneTypeName [.call noneCall []], some noneTy)
  | [(e, some .noneType)] => pure (.call noneTypeName [e], some noneTy)
  | rs => pure (.call (noMatchName "NoneType") (rs.map (borrowedTransfer ·.1)), some noneTy)

/-- The call of the method `m` that converts the value `e` of type `t`,
when that is a struct that conforms to the trait `k`, or to `kRaising`, whose
method may raise (#2047). -/
def structConversion (prog : Program) (k m : Name) (e : Expr) (t : Option Ty) :
    Option (Expr × Option Ty) := do
  let t ← t
  guard (conformsTo prog t k || conformsTo prog t (k ++ "Raising"))
  let (s, fd) ← declaredMethod prog (some t) m
  return (.call (methodCallee s m) [e], some fd.result)

/-- The conversion `T(e)` to the number type `t` of the inferred `e`, whose
type is `u`. -/
def numberConversion (prog : Program) (t : NumTy) (e : Expr) (u : Option Ty) :
    Expr × Option Ty :=
  if let some r := (guard (t == .float .float64)) *> structConversion prog "Floatable" "__float__" e u then r else
  match e, structConversion prog "Intable" "__int__" e u with
  | .int n, _ => (.num (.ofInt t n), some (.num t))
  | .num (.literal _), _ => given (.num t) (e, u)
  | _, some (e', u') =>
    let (e, u) := if t.isFloat then (e, u) else (e', u')
    if u == some (.num t) then (e, u) else (.unary (.cast t) e, some (.num t))
  | _, none => (.unary (.cast t) (borrowedTransfer e), some (.num t))

/-- What the new list `List(x)` takes its elements from, for the inferred `x`:
an optional value gives the one that it holds, or none, and anything else
stands for itself. Copies that the program sees are more than the list makes, and an optional value whose element may
stand for none has to be asked. -/
def listed (prog : Program) (r : Expr × Option Ty) : Expr :=
  if unsettled r.1 then (unsettledElement r).1 else
  let sees := prog.structs.any fun sd => sd.copyInit.isSome || sd.moveInit.isSome
  if let some (s, _) := declaredMethod prog r.2 heldList then .call (methodCallee s heldList) [borrowedTransfer r.1] else
  if sees || (r.2.bind (heldTy? prog)).isNone then r.1 else
  match borrowedTransfer r.1 with
  | .place p => .place (.field p heldField)
  | e => .place (.field (.deref "$refList" e) heldField)

/-- The view `Span(x)`, or the new list `List(x)`, of the elements of the
inferred `x`, a list, an array or a view (#1225). A view of a view only
reads its elements. -/
def elementsConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard ((f == "Span" || f == "List") && (findStruct prog f).isNone && (findFun prog f).isNone)
  if f == "List" && args.get.length > 1 then return (.call (noMatchName f) (args.get.map (borrowedTransfer ·.1)), none)
  let [(e, some t)] := args.get | none
  guard (f == "List" || !isTextSpan t)
  if f == "List" && t == .struct packTypeName then return (.call (noMatchName f) [e], none)
  if f == "List" then
    let elem : Option Ty := match t with
      | .list u | .array u _ | .listIter u _ => some u
      | t => (rangeType? t).map (·.elem) <|> heldTy? prog t
    return elem.elim (.call (noMatchName "$List") [borrowedTransfer e], none) fun u =>
      (.listInit u [borrowedTransfer (listed prog (e, some t))], some (.list u))
  let u ← match t with
    | .list u | .array u _ | .listIter u (.view _) => some u
    | _ => none
  let view := Ty.listIter u (.view .inferred)
  if isView t then return (readingView e, some (.listIter u (.view .reading)))
  let e := match e with
    | .list .unknown es => .list (.list u) es
    | e => e
  return (wholeView e, some view)

/-- The list `List[u](x)` of the inferred arguments `rs`. An iterator that a
variable could hold is walked for it (#1825). -/
def TyEnv.listMade (prog : Program) (env : TyEnv) (u : Ty) (rs : List (Expr × Option Ty)) : Expr × Option Ty :=
  let walked : Option (Expr × Option Ty) := do
    let [_] := rs | none
    env.iterValue? prog (appliedName "List" [Print.tyText u]) rs
  walked.getD
    (.listInit u (env.listSource prog (some u) (rs.map fun r => listed prog (iterPieces true r))), some (.list u))

/-- The view `Span[T](x)` of the elements of the inferred `x` (`typedSpan`),
which have the type that it names. A view that may change them needs an `x`
that may change; what fits no initializer keeps the type, which has none. -/
def TyEnv.typedSpanOf (prog : Program) (env : TyEnv) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == typedSpan)
  let (.list t@(.listIter u (.view access)) [], _) :: xs := args.get | none
  let read (e : Expr) : Expr := if let .place p := e then .copy p else e
  let given := xs.map fun x => read x.1
  -- A type that is none has an error of its own.
  let misfit := some (if validTy prog u then .call (noMatchName "Span") given else .list (.list u) [], some t)
  let [(e, v)] := xs | misfit
  let (e, v) := if e matches .list .unknown _ then env.retype prog (.list u) e else (e, v)
  let some (view, some w) := elementsConversion prog "Span" [(e, v)] | misfit
  let .listIter u' (.view own) := w | misfit
  if u != u' || (access == .changing && (own == .reading || !env.mutableAt prog e)) then misfit
  else if access == .reading && own != .reading then some (readingView view, some t)
  else some (view, some w)

/-- The view `Span[T, origin_of(p)](x)` of the elements of the inferred `x` (`typedSpan`), whose origin
must be the one written, or `StringSpan[o](x)` of a text (#1822). -/
def heldSpanOf (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (f == typedSpan)
  let (typed, _) :: xs := args.get | none
  -- Inference reads the empty value of the type as a view (`shownView`).
  let .list t@(.listIter u (.held ..)) [] := (match typed with
    | .method (.deref _ e) _ [] => e
    | e => e) | none
  let misfit := some (.call (noMatchName "Span") (xs.map (borrowedTransfer ·.1)), some t)
  -- The view of no text is that of the empty one.
  if xs.isEmpty && u == .struct "$text" then
    return (.list t [heldView ((givenText textSpan (.str "", some (.str ""))).elim (.str "") (·.1))], some t)
  let [(e, some v)] := xs | misfit
  let made := if u == .struct "$text" then givenText (heldViewTy t) (e, some v)
    else match elementsConversion prog "Span" [(e, some v)] with
      | some (view, some (.listIter w k)) => if w == u then some (view, some (.listIter w k)) else none
      | _ => none
  let some (view, _) := made | misfit
  return (.list t [heldView view], some t)

/-- An `Error` of values that write themselves: that of the `String` of them,
which writes each twice, as it does (#2056). -/
def TyEnv.errorOfValues (prog : Program) (env : TyEnv) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == "Error" && builtinName prog f)
  guard (args.get.any fun r => r.2.any isForeignText || r.2 != some staticText && r.2 != some (errorTy prog) &&
    r.2 matches some (.struct _) | some (.list _) | some (.array ..))
  let args := args.map (·.map writtenForeign)
  guard (args.get.all (·.2.any (printable prog)))
  let (text, _) ← env.stringConversion prog "String" args
  return (.call f [text], some (errorTy prog))

/-- The conversion that a call of the prelude's type `f` with the inferred
arguments `args` is, if it is one that the model has. The name is not
hidden by a variable, and a declaration of the program takes precedence.
`hash` and `repr` read a view as the text that it shows. -/
def TyEnv.valueConversion (prog : Program) (env : TyEnv) (f : Name)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) :=
  if let some r := referenceGiven? prog f args <|> env.unsettledCall? prog f args <|> foreignTextCall prog f args <|> env.errorOfValues prog f args then some r else
  let args := if f == "String" || f == "Error" then args.map (·.map writtenForeign) else args
  let args := if hashNames.contains f || f == "repr" then
      if args.get.any (·.2.any isForeignText) then args else args.map (·.map (ownText ∘ shownViews))
    else args.map fun args => walkedArgs prog f (lengthArgs prog f args)
  if let some r := iterFunction prog f args <|> env.iterValue? prog f args then some r else
  if let some r := vectorConversion prog f args <|> underivedInit? prog f args then some r else
  if let some r := noneConversion? prog f args then some r else
  if let some r := env.stringConversion prog f args <|> elementsConversion prog f args <|> env.typedSpanOf prog f args <|>
      heldSpanOf prog f args <|> sliceCreation prog f args then some r else
  let held := args.map (·.map (env.heldElement prog))
  if let some r := tupleConversion prog f held <|> optionalConversion prog f held <|> ownerConversion prog f args <|>
      textConversion prog f args <|> codepointConversion prog f args <|> env.decodedText prog f args <|> atomicConversion prog f args <|>
      hashConversion prog f args <|> packHead prog f args <|> textFunction prog f args <|>
      env.assertedCall prog f args <|> env.functionCall prog f args then some r else
  -- The arguments are inferred only for a conversion: any other call infers them itself.
  if let some r := (anyLengthOf? f).bind fun k => indexCast? k (args.get.map fun r => (borrowedTransfer r.1, r.2)) <|> vectorOfAny f args.get then some r else
  if f == "Scalar" && builtinName prog f then some (scalarOf args.get) else
  match numberCallee? prog f <|> anyLengthOf? f with
  | some t => if let some r := vectorToNumber t args.get then some r else match args.get with
    | [] => some (.num (.ofInt t 0), some (.num t))
    | [(e, u)] =>
      if t == .float .float64 && (textTy u || viewsText u) then
        some (receiverCall u (textFunctionName "atof") e [])
      else some (numberConversion prog t e u)
    -- Several numbers are lanes, and no number type has more than one.
    | args => some (.call (noMatchName f) (args.map (·.1)), none)
  | none =>
    if f != "Bool" || !builtinName prog f then none else
    match args.get with
    | [] => some (.bool false, some .bool)
    | [(.int n, _)] => some (.unary .truth (.num (.bool (n != 0))), some .bool)
    | [(.num (.literal x), _)] => some (.unary .truth (.num (.bool x.literalBool)), some .bool)
    -- Not even the call `Bool(True)` is a constant.
    | [(e@(.num (.int x)), _)] => some (.unary .truth (.unary (.cast (.int x.kind)) e), some .bool)
    | [(e, some .bool)] =>
      some (.unary .truth (if (Expr.folding e).test.isSome then .unary (.cast .bool) e else borrowedTransfer e), some .bool)
    | [(e, u)] =>
      if u.any testable then some (.unary .truth (borrowedTransfer e), some .bool)
      else structConversion prog "Boolable" "__bool__" e u <|> some
        (.call (noMatchName (if u matches some (.struct _) then methodCallee "Bool" "__init__" else f)) [e], none)
    | args => some (.call (noMatchName f) (args.map (·.1)), none)

/-- The conversion that the call of `f` is (`TyEnv.valueConversion`), where a
number type or `Bool` given a list literal converts the one value in it (`valueOfList`). -/
def TyEnv.conversion (prog : Program) (env : TyEnv) (f : Name)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) :=
  let t := if f == "Bool" && builtinName prog f then some .bool else (numberCallee? prog f).map Ty.num
  match t.map fun t => (t, args.get) with
  | some (t, [r]) => match valueOfList (env.leafTy prog) f t r with
    | .ok r => env.valueConversion prog f [r]
    | .error r => some r
  | _ => env.valueConversion prog f args

/-- The number of elements that the type `x` has, written `Array[T, n]`, as
`Array[T, n].length`. -/
def writtenLength (prog : Program) (x : Name) : Option Int := do
  guard (x.startsWith "Array[")
  let [.array _ n] ← appliedArguments prog (tupleName [x]) | none
  pure n

/-- The bound `m` that every value of the vector or number type `v` has (`numberBound`). -/
def laneBound? (v : VectorTy) (m : Name) : Option (Expr × Option Ty) := do
  let bound ← numberBound v.lane m
  return if v.length == 1 then (bound, some v.ty) else filled v v.lane bound

/-- The bound of a number type that the place `p` is, `T.MIN` or `T.MAX`,
where no variable hides the type's name, or `x.MAX` of a variable `x` that
is a number, which its type alone gives, the length of an array's type
(`writtenLength`), the case of an `enum` that `p` names so (`caseOfEnum`), the
constant of `String` that it is (`TyEnv.textMember`), or the method of a struct that it
names (`methodNamed`). -/
def TyEnv.typeMember (prog : Program) (env : TyEnv) (p : Place) : Option (Expr × Option Ty) :=
  let case := match p with
    | .field (.var x) m => caseOfEnum prog ((env.lookup x).getD (.struct x)) m
    | _ => none
  env.textMember prog p <|> case <|> env.typeConstant prog p <|> env.parametricValue prog p <|> methodNamed prog (fun x => (env.lookup x).isSome) p <|> bound <|>
    env.typeMemberValue prog p
where
  /-- The bound or the length of a type of numbers, and the case of a field. -/
  bound : Option (Expr × Option Ty) := match p with
  | .field (.var x) m => do
    if m == "length" && (env.lookup x).isNone then
      if let some n := writtenLength prog x then return (.num (.ofInt (.int .int) n), some .int)
    if x == "FloatLiteral" && (env.lookup x).isNone && builtinName prog x then
      return (← literalConstant m, some float64)
    -- A type of vectors has the bound in every lane, and a length (#1813).
    let v ← match env.lookup x with
      | some t => t.vector?
      | none => ((numberCallee? prog x).map (⟨·, 1⟩)) <|> VectorTy.ofName? x
    if m == "length" && (v.length != 1 || (env.lookup x).isSome) then
      if (findStruct prog "SIMDLength").any isLibraryLength then
        return (.call "SIMDLength" [.int v.length], some lengthTy)
      if v.length != 1 then return (.int v.length, some .int)
    laneBound? v m
  | .field (.deref _ (.num (.literal _))) m => (literalConstant m).map (·, some float64)
  | .field p m => do caseOfEnum prog (← env.placeTy prog p) m
  | _ => none

end MojoGrimoire.Parse
