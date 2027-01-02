import MojoGrimoire.Parse.CallForms
import MojoGrimoire.Parse.HiddenTypes

/-!
Type inference inside expressions, for `MojoGrimoire.Parse.Infer`.

Inference follows the program's declarations: the types of the parameters,
the variables so far and the fields of each struct, and the signature
of each call and method call; a call of an overloaded name names the declaration
that fits its arguments best (`TyEnv.overloadCall`, #417). A variable takes the
type of its initial value, `None` for a call that gives nothing, unless
it declares one. A literal takes the type expected there: that of
its variable, the place assigned to, the function's result,
the parameter it is passed to, or the elements of what
holds it. A literal `[e]` of one `Int` element where an
`Int` is expected is an `Int`, the value of `e`, read as the operand `e`
is: a place in it once every operand is evaluated. So inference
puts `e` there, unless `e` is made only of literals and operators: that
literal stays, typed `Int`, since Mojo computes no index that holds it at
compile time. Passed `mut` or `ref`, the literal is a temporary and stays too
(`Forms.passed`), and a function that returns a reference expects no `Int` of what
it returns, which must be a place. A literal of any other length where an `Int`
is expected is typed `Int` too, and so is each of its elements, an error. An `Int` is also expected by a list, array or `Int`
index, and by either operand of an operator other than `and` and `or` whose
other operand is an `Int`, but for a literal on the left of a comparison
or arithmetic operation that holds a place whose value is not implicitly
copyable and an element that does not fit `Int`: it keeps its own type, so its
copies come first. Where none is expected, it is an
`Array[t, n]` of its `n` elements, with the type `t` of the first: what
holds the literal gets it, and its own type stays `unknown`. Passed to
the built-in `len`, it is expected to have the type `Array[t, n]` of its first
element's type; an empty literal, or one whose first element is, has none. What inference
cannot find stays `unknown`. Nothing is
expected of the arguments of `List[u](e₁, …, eₙ)`. A single one is taken by
`ref`, which borrows `p^`. Calls of values are in `InferFn`. A method call
whose receiver names a struct and no variable in scope is a call of the function
`S.m`; `Self` in a struct's methods is its name (`resolveSelf`).

An operator, a subscript, an in-place operator and a call whose operand is a
struct that declares the method become calls of the method, as `Dispatch`
decides; a literal operand is inferred as an argument of the method's
other parameter (`Forms.passed`, `literalArg`), so that one passed `mut` or `ref`
stays a temporary. No method is chosen whose `mut` parameter an operand cannot
be passed to. The value of an assignment through a setter is read when evaluated
(`eagerValue`). A user-defined subscript passed `mut` or `ref`, bound with `ref`
or returned by reference stays a place without calling the getter. A
field, an element or a method of such a subscript is one of what the getter
gives, held in a temporary or referred to (`inferBase`, #1599).

What an expression holds is inferred once, for every type that may be expected of it (`inferForms`, #2474).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Infers inside the place `p`, and gives its type, if it has one. -/
def inferPlace (prog : Program) (env : TyEnv) : Place → InferredPlace
  | .var x => ⟨.var x, env.lookup x, false⟩
  | .deref x e =>
    let r := if startsExpected e then env.settle prog ((ownForms prog env e).expecting env.start) else (inferForms prog env e).expecting .unknown
    valuePlace x (if r.1 matches .list .unknown _ then env.retype prog (r.2.getD .unknown) r.1 else r)
  | .field p f =>
    have := sizeOf_name_pos f
    if let some (e, t) := env.textMember prog (.field p f) then ⟨.deref "$refText" e, t, false⟩ else
    (env.memberPlace prog (.field p f)).getD <|
    let ⟨p', t, _⟩ := inferBase prog env p
    (env.viewPart? prog p' t f).getD (memberPlace prog p' t f)
  | .index p i =>
    have := sizeOf_expr_pos i
    let ⟨p', t, _⟩ := inferBase prog env p
    let index := inferForms prog env i
    if let some (e, t) := env.listSlice prog p' t i fun _ => index.expecting .unknown then ⟨.deref "$refSlice" e, t, false⟩ else
    env.rangeRead prog p' t fun exp => placeIndex (intIndex exp (index.expecting exp) t)
  | .transferred p =>
    let q := inferPlace prog env p
    if env.keepsTransferred prog p q && !isCondValue (.transferred p) then q
    else ⟨.transferred q.place, q.ty, false⟩
  termination_by p => (sizeOf p, 0)

/-- Infers inside the place `p` that a member is taken from: a subscript that
a getter reads is a reference to what the call gives. -/
def inferBase (prog : Program) (env : TyEnv) (p : Place) : InferredPlace :=
  if getterSubscript prog env p then
    let (e, t) := (inferForms prog env (.place p)).expecting .unknown
    ⟨.deref "$refItem" e, t, false⟩
  else (inferPlace prog env p).shown
  termination_by (1 + sizeOf p, 4)

/-- Whether a getter of a struct reads `p`. -/
def getterSubscript (prog : Program) (env : TyEnv) : Place → Bool
  | .index q i =>
    have := sizeOf_expr_pos i
    (declaredMethod prog (inferBase prog env q).ty (getterOf i)).isSome
  | _ => false
  termination_by p => (sizeOf p, 2)

/-- What `inferExpr` gives the expression `e`. What no type expected of it
changes is inferred once. -/
def inferForms (prog : Program) (env : TyEnv) (e : Expr) : Forms :=
  let own := Thunk.mk fun _ => ownForms prog env e
  let expecting := fun exp => env.givenLate prog exp <| inferConverted prog exp (braces := inBraces e) fun exp =>
    env.settle prog <| (if usesStart e then ownForms prog { env with start := exp } e else own.get).expecting exp
  let given := fun prm => (env.inferPassed prog prm e expecting).1
  { e, expecting
    passed := fun prm => match e with
      | .place (.var x) => if prm.keepsPlace then passedName prog env prm x else given prm
      | .place p =>
        if prm.keepsPlace && !isCondValue p && !getterSubscript prog env p then (inferPlace prog env p).read else given prm
      | a => indexArg (some prm) a (given prm)
    len := Thunk.mk fun _ => match own.get.len with
      | some r => r.get
      | none => expecting .unknown }
  termination_by (sizeOf e, 3)

/-- The forms of `e` before a type expected of it converts it. Only a name, a
literal and a call that `readsExpected` read that type. -/
def ownForms (prog : Program) (env : TyEnv) (e : Expr) : OwnForms :=
  match e with
  | .place (.var f) => { expecting := fun exp => nameValue prog env f exp }
  | .call "$turned" [e, _] => { expecting := (inferForms prog env e).expecting }
  | .call "$dead" [e] =>
    let own := inferForms prog env e
    { expecting := fun exp => deadText (own.expecting exp) }
  | .call f args =>
    let own := args.attach.map fun ⟨a, _⟩ => inferForms prog env a
    if readsExpected f then { expecting := fun exp => env.calledForms prog exp f own }
    else .fixed (.mk fun _ => env.calledForms prog .unknown f own)
  | .list t es =>
    let own := es.attach.map fun ⟨a, _⟩ => inferForms prog env a
    { expecting := fun exp => env.literalForm prog t exp es (Forms.list own) (Forms.args own)
      len := match t, own with
        | .unknown, first :: rest => some (first.len.map (lenConverted · rest.length (Forms.list rest)))
        | _, _ => none }
  | .withDrops e pre early post =>
    let own := inferForms prog env e
    { expecting := fun exp => let (e', t) := own.expecting exp; (.withDrops e' pre early post, t) }
  | .temp x e =>
    let own := inferForms prog env e
    { expecting := fun exp => let (e', t) := own.expecting exp; (.temp x e', t) }
  | .int k => .fixed (.pure (.int k, some .int))
  | .num x => .fixed (.pure (.num x, some (.num x.ty)))
  | .bool b => .fixed (.pure (.bool b, some .bool))
  | .str s => .fixed (.pure (.str s, some (.str s)))
  | .place (.index q i) => .fixed (.mk fun _ => inferSubscript prog env q i)
  | .place p => .fixed (.mk fun _ => (inferPlace prog env p).value prog env)
  | .transfer p => .fixed (.mk fun _ => env.transferOf prog p (inferPlace prog env p))
  | .copy p => .fixed <| .mk fun _ =>
    match p with
    | .index q i => let ⟨q', qt, _⟩ := inferBase prog env q; match indexGetter prog env q' qt i with
      | some (e, t, _) => env.copyOf prog (.deref "$refItem" e) t
      | none => let r := inferPlace prog env (.index q i); env.copyOf prog r.place r.ty
    | p => let r := inferPlace prog env p; env.copyOf prog r.place r.ty
  | .method p "$seen" args => .fixed <| .mk fun _ =>
    have := sizeOf_args_pos args
    let q := inferBase prog env p
    (match q.place with | .deref _ e => e | p => .place p, q.ty)
  | .method p m args => .fixed (.mk fun _ => inferMethod prog env p m args)
  | .unary op a => .fixed (.mk fun _ => unaryCall prog op ((inferForms prog env a).expecting .unknown))
  | .binary op a b => .fixed <| .mk fun _ =>
    let (left, right) := (inferForms prog env a, inferForms prog env b)
    let x := operandBeside prog op true (right.expecting .unknown).2 a left.expecting
    env.operation prog op a b x right.expecting
  | .listInit u args => .fixed <| .mk fun _ =>
    let u := env.collectionType prog false u
    env.listMade prog u (Forms.list (args.attach.map fun ⟨a, _⟩ => inferForms prog env a) [])
  | .funRef f => .fixed (.mk fun _ => (.funRef f, (findFun prog f).map (functionTy prog)))
  | .callValue s c args => .fixed <| .mk fun _ =>
    let own := args.attach.map fun ⟨a, _⟩ => inferForms prog env a
    let (c', t) := (inferForms prog env c).expecting .unknown
    let t := foreignType s c' (Forms.list own []) <|> t
    let (e, u) := valueCall prog (Forms.args own) c' t
    (e, if t.isSome && t == env.invalidRange then t else u)
  termination_by (sizeOf e, 1)

/-- Infers the subscript `q[i]`, read as a value. -/
def inferSubscript (prog : Program) (env : TyEnv) (q : Place) (i : Expr) : Expr × Option Ty :=
  let ⟨q', qt, _⟩ := inferBase prog env q
  let index := inferForms prog env i
  if let some r := unsettledSubscript? prog env q qt i fun _ => index.expecting .unknown then r else
  if textTy qt || viewsText qt then
    textIndex qt (stringReceiver q') (index.expecting .unknown).1
  else
  if let some r := env.listSlice prog q' qt i fun _ => index.expecting .unknown then r else
  match indexGetter prog env q' qt i with
  | some (g, t, _) => (g, t)
  | none =>
    let a := env.rangeRead prog q' qt fun exp => placeIndex (intIndex exp (index.expecting exp) qt)
    (a.read, a.ty)
  termination_by (sizeOf (Expr.place (.index q i)), 0)

/-- Infers the call of the method `m` of the place `p`. -/
def inferMethod (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) : Expr × Option Ty :=
  have := sizeOf_args_pos args
  let own := args.attach.map fun ⟨a, _⟩ => inferForms prog env a
  if let some g := boundName? m then boundMethod prog env ((inferForms prog env (.place p)).expecting .unknown) g
    (Forms.list own []) (Forms.args own) else
  let typed := Thunk.mk fun _ => Forms.list own []
  let element := match hp : p with
    | .index q i =>
      let ⟨q', qt, _⟩ := inferPlace prog env q
      have : sizeOf i < sizeOf p := by rw [hp]; simp only [Place.index.sizeOf_spec]; omega
      match indexGetter prog env q' qt i with
      | some (g, _, fd) => (elementMethod prog fd m).map fun s =>
        env.elementCall prog s m g typed
          (Forms.argsWith own · (env.reusedArgs prog args typed.get))
      | none => none
    | _ => none
  if let some r := element then r else
  let ⟨p', pt, _⟩ := inferBase prog env p
  if let some r := calledCase prog p' pt m (Forms.args own) <|> env.earlyCall prog p' pt m typed then r else
  let m := if m == "__iter__" && args.isEmpty && (pt matches some (.list _)) &&
    (p' matches .transferred _) then "$intoIter" else m
  if let some r := variantCall? prog env p' pt m typed <|> staticCall? prog p' pt m typed then r else
  let m := typedMethodName prog env pt m args typed
  let getter := env.stringGetter prog p'
  let pointer := m == pointerMaker || (textPointers.contains m && pt == some .string && getter.isNone) ||
    m == "unsafe_ptr" && (pt == some staticText || pt.any isTextSpan)
  if !pointer && (textMethod pt m || getter.isSome) then
    let m := textWriterName prog m args (typed.get.map shownTy)
    let ps := (StringOp.ofMethod m).map (·.signature.params.tail)
    receiverCall pt m (getter.getD (stringReceiver p')) (Forms.args own (ps.getD [])) (ts := typed.get.map (·.2))
  else
  let sig := pt.bind fun t => (methodSig prog t m args.length).toOption
  match p, pt with
  | .var x, none =>
    let (x, m) := (atomicOperation prog x m typed).getD (x, m)
    match (findStruct prog x).filter fun _ => (sliceOf m).isNone with
    | some sd =>
      env.namedMethodCall prog sd x m typed args.length
        (Forms.argsWith own · (env.reusedArgs prog args typed.get)) (Forms.args own)
    | none => (.method (if p' == .var "Atomic" then .var x else p') m (Forms.args own []), none)
  | _, _ =>
    let pad := match pt with
      | some (.struct s) => defaultArgs prog (methodCallee s m) (args.length + 1)
      | _ => []
    match (genericMethod prog pt m).bind fun g =>
        env.genericCall prog g typed.get pad with
    | some (g, ps, r) => (.method p' g (Forms.args own ps ++ pad), some r)
    | none =>
    match env.overloadCall prog (pt.elim [] (valueCandidates prog · m)) m
        (Thunk.mk fun _ => (.place p', pt) :: typed.get) true
        (Forms.argsWith own · (env.reusedArgs prog args typed.get)) (.method p' ·) with
    | some r => r
    | none =>
    let ft := pt.bind fun t => (fieldOf prog t m).toOption
    match sig, callableCall? prog (Forms.args own) (.place (.field p' m)) ft with
    | none, some r => r
    | _, _ => listSubscript prog env typed pt p' m (env.methodResult pt sig args.length) args
      (Thunk.mk fun _ => env.listSource prog (pt.bind (listInitElem · m))
        (Forms.args own (sig.elim [] (·.params)) ++ pad))
  termination_by (sizeOf (Expr.method p m args), 0)

/-- The call of the getter that reads `q[i]`, where `q` has the type `t`
(`TyEnv.getterCall`), also with several indices (`boundIndicesCall`). -/
def indexGetter (prog : Program) (env : TyEnv) (q : Place) (t : Option Ty) (i : Expr) :
    Option (Expr × Option Ty × FunDecl) :=
  match i with
  | .call f args =>
    if isBoundIndices f then
      let own := args.attach.map fun ⟨a, _⟩ => inferForms prog env a
      env.boundGetter prog q t i (Forms.args own) (Forms.list own [])
    else env.getterCall prog q t (.call f args) (inferForms prog env (.call f args)).expecting
  | i => env.getterCall prog q t i (inferForms prog env i).expecting
  termination_by (sizeOf i, 4)
end

/-- Infers inside the expression `e`, expected to have the type `exp`
(`unknown` when nothing is expected), and gives its type, if it has one.
An integer literal takes a number type expected (`given`). -/
def inferExpr (prog : Program) (env : TyEnv) (exp : Ty) (e : Expr) : Expr × Option Ty :=
  (inferForms prog env e).expecting exp

/-- `inferExpr`, but for the type that a literal takes. -/
def inferOwn (prog : Program) (env : TyEnv) (exp : Ty) (e : Expr) : Expr × Option Ty :=
  (ownForms prog env e).expecting exp

/-- Infers inside each of the expressions `es`, expected to have the types
`exps` in order, or `unknown` past their end. -/
def inferList (prog : Program) (env : TyEnv) (exps : List Ty) (es : List Expr) : List (Expr × Option Ty) :=
  Forms.list (es.map (inferForms prog env)) exps

/-- Infers the arguments `args` of a call to the parameters `params`,
with no type expected past their end. A place
passed `mut` or `ref` stays a place: a subscript of a struct there is not
read through its getter, which the model does not yet write back (#198).
A literal `[e]` that inference replaced by `e` is a literal again when
it is passed `mut` or `ref`: Mojo passes a temporary there, not the place
or the reference `e` names. -/
def inferArgs (prog : Program) (env : TyEnv) (params : List Param) (args : List Expr) : List Expr :=
  Forms.args (args.map (inferForms prog env)) params

/-- `inferArgs`, with the arguments that are inferred already
(`TyEnv.reusedArgs`) taken as they are. -/
def inferArgsWith (prog : Program) (env : TyEnv) (params : List Param) (args : List Expr)
    (reused : List (Expr × (Param → Option Expr))) : List Expr :=
  Forms.argsWith (args.map (inferForms prog env)) params reused

end MojoGrimoire.Parse
