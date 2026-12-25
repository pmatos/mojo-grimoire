import MojoGrimoire.Parse.ValueTransfer
import MojoGrimoire.Parse.Counters
import MojoGrimoire.Parse.HiddenTypes
import MojoGrimoire.Parse.ConditionalTypes
import MojoGrimoire.Parse.BoundCalls
import MojoGrimoire.Parse.WriterCalls
import MojoGrimoire.Parse.NamedCalls
import MojoGrimoire.Parse.VectorInits
import MojoGrimoire.Parse.GetterCalls

/-!
Type inference inside expressions, for `MojoGrimoire.Parse.Infer`.

Inference follows the program's declarations: the types of the parameters, of
the variables declared so far, of the fields of each struct, and the signature
of each call and method call; a call of an overloaded name names the declaration
that fits its arguments best (`TyEnv.overloadCall`, #417). A variable takes the
type of its initial value, `None` for a call that returns nothing, unless
it declares one. A literal takes the type expected there: the declared type of
its variable, the type of the place assigned to, the function's result
when it is returned, the parameter it is passed to, or the element type of the
literal or list that holds it. A literal `[e]` of one `Int` element where an
`Int` is expected is an `Int`, the value of `e`, read as the operand `e`
is: a place in it once every operand of the operation is evaluated. So inference
puts `e` there, unless `e` is made only of literals and operators: that
literal stays, typed `Int`, since Mojo computes no index that holds it at
compile time. Passed `mut` or `ref`, the literal is a temporary and stays too
(`inferArg`), and a function that returns a reference expects no `Int` of what
it returns, which must be a place. A literal of any other length where an `Int`
is expected is typed `Int` too, and so is each of its elements; the checker
rejects it (#153, #154). An `Int` is also expected by a list, array or `Int`
index, and by either operand of an operator other than `and` and `or` whose
other operand is an `Int` (#160), but for a literal on the left of a comparison
or arithmetic operation that holds a place whose value is not implicitly
copyable and an element that does not fit `Int`: it keeps its own type, so its
copies come first (#338, #763). A literal compared with an array or a list takes
that operand's type when it fits (`Compared`). Where none is expected, it is an
`Array[t, n]` of its `n` elements, with the type `t` of the first: inference
gives it to what holds the literal, and leaves the literal's own type `unknown`,
which tells it from a literal that initializes an expected type (#46). Passed to
the built-in `len`, it is expected to have the type `Array[t, n]` of its first
element's type; an empty literal, or one whose first element is, has none
(#341). What inference
cannot find stays `unknown`, which the checker rejects (#123). Nothing is
expected of the arguments of `List[u](e₁, …, eₙ)`. A single one is taken by
`ref`, which borrows `p^`. Calls of values are in `InferFn`. A method call
whose receiver names a struct and no variable in scope is a call of the function
`S.m` (#387); `Self` in a struct's own methods is its name (`resolveSelf`).

An operator, a subscript, an in-place operator and a call whose operand is a
struct that declares the method become calls of the method, as `Dispatch`
decides (#191); a literal operand is inferred as an argument of the method's
other parameter (`inferArg`, `literalArg`), so that one passed `mut` or `ref`
stays a temporary. No method is chosen whose `mut` parameter an operand cannot
be passed to: a `ref` binding may change what it points to when its target may.
The value of an assignment through a setter is read when evaluated
(`eagerValue`). A user-defined subscript passed `mut` or `ref`, bound with `ref`
or returned by reference stays a place without calling the getter (#198). A
field, an element or a method of such a subscript is one of what the getter
gives, held in a temporary or referred to (`inferBase`, #1599).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Infers inside the place `p`, and gives its type, if it has one. -/
def inferPlace (prog : Program) (env : TyEnv) : Place → InferredPlace
  | .var x => ⟨.var x, env.lookup x, false⟩
  | .deref x e =>
    let r := inferExpr prog env .unknown e
    valuePlace x (if r.1 matches .list .unknown _ then env.retype prog (r.2.getD .unknown) r.1 else r)
  | .field p f =>
    have := sizeOf_name_pos f
    if let some (e, t) := env.textMember prog (.field p f) then ⟨.deref "$refText" e, t, false⟩ else
    (env.memberPlace prog (.field p f)).getD <|
    let ⟨p', t, _⟩ := inferBase prog env p
    memberPlace prog p' t f
  | .index p i =>
    have := sizeOf_expr_pos i
    let ⟨p', t, _⟩ := inferBase prog env p
    if let some (e, t) := env.listSlice prog p' t i fun _ => inferExpr prog env .unknown i then ⟨.deref "$refSlice" e, t, false⟩ else
    env.rangeRead prog p' t fun exp => placeIndex (intIndex exp (inferExpr prog env exp i))
  | .transferred p =>
    let q := inferPlace prog env p
    if env.keepsTransferred prog p q && !isCondValue (.transferred p) then q
    else ⟨.transferred q.place, q.ty, false⟩
  termination_by p => (sizeOf p, 0)

/-- Infers inside the place `p` that a member is taken from: a subscript that
a getter reads is a reference to what the call gives. -/
def inferBase (prog : Program) (env : TyEnv) (p : Place) : InferredPlace :=
  if getterSubscript prog env p then
    let (e, t) := inferExpr prog env .unknown (.place p)
    ⟨.deref "$refItem" e, t, false⟩
  else (inferPlace prog env p).shown
  termination_by (1 + sizeOf p, 2)

/-- Whether a getter of a struct reads the place `p`. -/
def getterSubscript (prog : Program) (env : TyEnv) : Place → Bool
  | .index q i =>
    have := sizeOf_expr_pos i
    (declaredMethod prog (inferBase prog env q).ty (getterOf i)).isSome
  | _ => false
  termination_by p => (sizeOf p, 2)

/-- Infers inside the expression `e`, expected to have the type `exp`
(`unknown` when nothing is expected), and gives its type, if it has one.
An integer literal takes the type of a number expected (`given`). -/
def inferExpr (prog : Program) (env : TyEnv) (exp : Ty) (e : Expr) : Expr × Option Ty :=
  env.givenAs prog exp (inferConverted prog exp fun exp => env.settle prog (inferOwn prog env exp e))
  termination_by (sizeOf e, 1)

/-- `inferExpr`, but for the type that a literal takes. -/
def inferOwn (prog : Program) (env : TyEnv) (exp : Ty) : Expr → Expr × Option Ty
  | .int k => (.int k, some .int)
  | .num x => (.num x, some (.num x.ty))
  | .bool b => (.bool b, some .bool)
  | .str s => (.str s, some (.str s))
  | .place (.index q i) =>
    let ⟨q', qt, _⟩ := inferBase prog env q
    if textTy qt || viewsText qt then
      textIndex qt (stringReceiver q') (inferExpr prog env .unknown i).1
    else
    if let some r := env.listSlice prog q' qt i fun _ => inferExpr prog env .unknown i then r else
    match indexGetter prog env q' qt i with
    | some (g, t, _) => (g, t)
    | none =>
      let a := env.rangeRead prog q' qt fun exp => placeIndex (intIndex exp (inferExpr prog env exp i))
      (a.read, a.ty)
  | .place (.var f) => nameValue prog env f exp
  | .place p =>
    let q := inferPlace prog env p; (q.read, q.ty)
  | .transfer p =>
    let q := inferPlace prog env p
    env.transferOf prog p q
  | .copy p =>
    match p with
    | .index q i => let ⟨q', qt, _⟩ := inferBase prog env q; match indexGetter prog env q' qt i with
      | some (e, t, _) => env.copyOf prog (.deref "$refItem" e) t
      | none => let r := inferPlace prog env (.index q i); env.copyOf prog r.place r.ty
    | p => let r := inferPlace prog env p; env.copyOf prog r.place r.ty
  | .call "$turned" [e, _] => inferExpr prog env exp e
  | .call f args =>
    if f == typeCall then (.call f args, none) else
    if let some g := boundName? f then
      boundCall prog env g (inferList prog env [] args) (inferArgs prog env · args) else
    if f == tupleCall then tupleLiteral prog exp args.length (fun ts => (inferList prog env ts args).map (env.heldElement prog)) else
    if f == condCall then env.conditional prog exp args (inferList prog env · args) else
    if let some r := counterCall? prog env f args.length (inferList prog env · args) <|>
        env.bracedNumber prog f exp (.mk fun _ => inferList prog env [] args) <|> bracesValue prog env f exp args.length (inferList prog env · args) then r else
    if let some r := (expectedCase prog exp f args (inferArgs prog env · args)).or
      (env.identity prog f (inferList prog env [] args)) then r else
    match callableCall? prog (inferArgs prog env · args) (.place (.var f)) (env.lookup f) with
    | some r => r
    | none =>
      let hidden := (env.lookup f).isSome
      let typed := Thunk.mk fun _ => inferList prog env [] args
      if let some r := (if hidden then none else env.conversion prog f typed) then r else
      if let some r := (if hidden then none else sharedConversion prog f typed (inferArgs prog env · args)) then r else
      if !hidden && builtinIteration prog f then
        let (es, ts) := typed.get.unzip
        (.call f es, env.iterationType f ts)
      else
      let (base, cands) := if hidden then (f, []) else callCandidates prog f
      let argsFor := fun ps => inferArgsWith prog env ps args (env.reusedArgs prog args typed.get)
      match env.overloadCall prog cands base typed false argsFor .call with
      | some r => r
      | none =>
      let pad := if hidden then [] else
        defaultArgs prog (if (calleeStruct prog f).isSome then f ++ ".__init__" else f) args.length
      match if hidden || (inferredCallee prog f).isNone then none
          else env.genericCall prog f typed.get pad with
      | some (g, ps, r) => (.call g (inferArgs prog env ps args ++ pad), some r)
      | none =>
      let sig := if hidden then none else (callSig prog f).toOption
      let params := sig.elim
        (if builtinRange prog f && !hidden then
          rangeParams args.length (rangeElement prog env (typed.get.map (·.1))) else []) (·.params)
      let args' := if cands.length ≥ 2 then argsFor params
        else if f == "len" && !hidden && sig.isNone then inferLenArgs prog env args
        else if f == "print" && !hidden && builtinPrint prog then typed.get.map (fun arg => borrowedTransfer (env.printArg prog arg))
        else if params.isEmpty then typed.get.map (textArg prog f)
        else inferArgs prog env params args
      (.call f (args' ++ pad), if hidden then none else
        if builtinRange prog f then env.rangeResult args.length (rangeElement prog env args')
        else sig.elim (unsignedResult prog f args) (some ·.result))
  | .method p "$seen" args =>
    have := sizeOf_args_pos args
    let q := inferBase prog env p
    (match q.place with | .deref _ e => e | p => .place p, q.ty)
  | .method p m args =>
    have := sizeOf_args_pos args
    if let some g := boundName? m then boundMethod prog env (inferExpr prog env .unknown (.place p)) g
      (inferList prog env [] args) (inferArgs prog env · args) else
    let typed := Thunk.mk fun _ => inferList prog env [] args
    let element := match hp : p with
      | .index q i =>
        let ⟨q', qt, _⟩ := inferPlace prog env q
        have : sizeOf i < sizeOf p := by rw [hp]; simp only [Place.index.sizeOf_spec]; omega
        match indexGetter prog env q' qt i with
        | some (g, _, fd) => (elementMethod prog fd m).map fun s =>
          env.elementCall prog s m g typed
            (inferArgsWith prog env · args (env.reusedArgs prog args typed.get))
        | none => none
      | _ => none
    if let some r := element then r else
    let ⟨p', pt, _⟩ := inferBase prog env p
    if let some r := env.earlyCall prog p' pt m typed then r else
    let m := if m == "__iter__" && args.isEmpty && (pt matches some (.list _)) &&
      (p' matches .transferred _) then "$intoIter" else m
    if let some r := variantCall? prog p' pt m typed <|> staticCall? prog p' pt m then r else
    let m := typedMethodName prog pt m args typed
    let getter := env.stringGetter prog p'
    let pointer := m == pointerMaker || (textPointers.contains m && pt == some .string && getter.isNone) ||
      m == "unsafe_ptr" && (pt == some staticText || pt.any isTextSpan)
    if !pointer && (textMethod pt m || getter.isSome) then
      let m := textWriterName prog m args (typed.get.map shownTy)
      let ps := (StringOp.ofMethod m).map (·.signature.params.tail)
      receiverCall pt m (getter.getD (stringReceiver p')) (inferArgs prog env (ps.getD []) args) (ts := typed.get.map (·.2))
    else
    let sig := pt.bind fun t => (methodSig prog t m args.length).toOption
    match p, pt with
    | .var x, none =>
      match (findStruct prog x).filter fun _ => (sliceOf m).isNone with
      | some sd =>
        env.namedMethodCall prog sd x m typed args.length
          (inferArgsWith prog env · args (env.reusedArgs prog args typed.get)) (inferArgs prog env · args)
      | none => (.method p' m (inferArgs prog env [] args), none)
    | _, _ =>
      let pad := match pt with
        | some (.struct s) => defaultArgs prog (methodCallee s m) (args.length + 1)
        | _ => []
      match (genericMethod prog pt m).bind fun g =>
          env.genericCall prog g typed.get pad with
      | some (g, ps, r) => (.method p' g (inferArgs prog env ps args ++ pad), some r)
      | none =>
      match env.overloadCall prog (pt.elim [] (valueCandidates prog · m)) m
          (Thunk.mk fun _ => (.place p', pt) :: typed.get) true
          (inferArgsWith prog env · args (env.reusedArgs prog args typed.get)) (.method p' ·) with
      | some r => r
      | none =>
      let ft := pt.bind fun t => (fieldOf prog t m).toOption
      match sig, callableCall? prog (inferArgs prog env · args) (.place (.field p' m)) ft with
      | none, some r => r
      | _, _ => listSubscript prog env typed pt p' m (env.methodResult pt sig args.length) args
        (Thunk.mk fun _ => borrowedSource (pt.bind (listInitElem · m))
          (inferArgs prog env (sig.elim [] (·.params)) args ++ pad))
  | .unary op a => unaryCall prog op (inferExpr prog env .unknown a)
  | .binary op a b =>
    let x := inferExpr prog env (besideCase (env.leafTy prog b) a) a
    env.binary prog op a b x (inferExpr prog env (besideCase x.2 b) b)
  | .list t es =>
    let t := if t == .unknown && isSequenceTy exp then exp else resolveOrigins prog env.located (env.collectionType prog true t)
    if let some r := libraryCreation? prog env t es.length (inferList prog env · es) <|> appliedCreation prog t es.length (inferList prog env · es) (inferArgs prog env · es) then r else
    literalResult t exp (fun u => mergedValues prog (inferList prog env (List.replicate es.length u) es))
  | .listInit u args =>
    let u := env.collectionType prog false u
    let args' : List Expr := (inferList prog env [] args).map fun r => listed prog (iterPieces true r)
    (.listInit u (match args' with | [a] => [borrowedTransfer a] | as => as),
      some (.list u))
  | .withDrops e pre early post =>
    let (e', t) := inferExpr prog env exp e
    (.withDrops e' pre early post, t)
  | .temp x e => let (e', t) := inferExpr prog env exp e; (.temp x e', t)
  | .funRef f => (.funRef f, (findFun prog f).map (funTy prog))
  | .callValue s c args =>
    let (c', t) := inferExpr prog env .unknown c
    let t := foreignType s c' (inferList prog env [] args) <|> t
    let (e, u) := valueCall prog (inferArgs prog env · args) c' t
    (e, if t.isSome && t == env.invalidRange then t else u)
  termination_by e => (sizeOf e, 0)

/-- Infers inside the arguments `args` of a call to the parameters `params`,
with no type expected past their end. A place
passed `mut` or `ref` stays a place: a subscript of a struct there is not
read through its getter, which the model does not yet write back (#198).
A literal `[e]` that inference replaced by `e` is a literal again when
it is passed `mut` or `ref`: Mojo passes a temporary there, not the place
or the reference `e` names. -/
def inferArgs (prog : Program) (env : TyEnv) : List Param → List Expr → List Expr
  | prm :: prms, a :: args => inferArg prog env prm a :: inferArgs prog env prms args
  | [], args => (inferList prog env [] args).map (·.1)
  | _ :: _, [] => []
  termination_by _ args => (sizeOf args, 3)

/-- The call of the getter that reads `q[i]`, where `q` has the type `t`
(`TyEnv.getterCall`), also with several indices (`boundIndicesCall`). -/
def indexGetter (prog : Program) (env : TyEnv) (q : Place) (t : Option Ty) (i : Expr) :
    Option (Expr × Option Ty × FunDecl) :=
  match i with
  | .call f args =>
    if f == boundIndicesCall then env.boundGetter prog q t (inferArgs prog env · args)
    else env.getterCall prog q t (.call f args) fun t => inferExpr prog env t (.call f args)
  | i => env.getterCall prog q t i fun t => inferExpr prog env t i
  termination_by (sizeOf i, 2)

/-- `inferArgs`, but each argument that `done` already holds inferred
(`TyEnv.reusedArgs`) is taken from it, not inferred again. -/
def inferArgsWith (prog : Program) (env : TyEnv) :
    List Param → List Expr → List (Expr × (Param → Option Expr)) → List Expr
  | [], _, ds => ds.map (·.1)
  | prm :: prms, a :: args, (_, reuse) :: ds =>
    (match reuse prm with | some e => e | none => inferArg prog env prm a) ::
      inferArgsWith prog env prms args ds
  | prms, args, _ => inferArgs prog env prms args
  termination_by _ args _ => (sizeOf args, 5)

/-- Infers inside the argument `a` passed to the parameter `prm`
(`inferArgs`): passed `mut` or `ref`, a place is not read, but a function's
name is still the function as a value and `None` its value (`nameValue`), and a subscript of a
struct that declares `__getitem__`, passed `mut`, is a call of its getter,
whose result the setter stores back, or which is the reference it returns,
or else a value that may not change (#1582). -/
def inferArg (prog : Program) (env : TyEnv) (prm : Param) : Expr → Expr
  | .place (.var x) =>
    if prm.keepsPlace then (inferPassed prog prm (.place (.var x)) fun _ => nameValue prog env x).1
    else (inferExpr prog env prm.ty (.place (.var x))).1
  | .place p =>
    if prm.conv == .mutable && getterSubscript prog env p then (inferExpr prog env prm.ty (.place p)).1
    else if prm.keepsPlace then (inferPlace prog env p).read
    else (inferExpr prog env prm.ty (.place p)).1
  | a => indexArg (some prm) a (inferPassed prog prm a fun exp => inferExpr prog env exp a).1
  termination_by a => (sizeOf a, 2)

/-- Infers inside the arguments `args` of the built-in `len`: one literal
with no type expected is converted as `inferLenLiteral` says (#341). -/
def inferLenArgs (prog : Program) (env : TyEnv) : List Expr → List Expr
  | [a] => [borrowedTransfer (inferLenLiteral prog env a).1]
  | args => inferArgs prog env [] args
  termination_by args => (sizeOf args, 4)

/-- Infers inside the literal `[e₁, …, eₙ]` with no type expected that is
passed to the built-in `len`, and gives its type, as the compiler converts
it to `len`'s parameter (#341): `e₁` is inferred once, by this rule when it
is such a literal, and the others are expected to have its type
(`lenConverted`). Any other argument is inferred with no type expected. -/
def inferLenLiteral (prog : Program) (env : TyEnv) : Expr → Expr × Option Ty
  | .list .unknown (e@(.list .unknown (_ :: _)) :: es) =>
    lenConverted (inferLenLiteral prog env e) es.length (inferList prog env · es)
  | .list .unknown (e :: es) =>
    lenConverted (inferExpr prog env .unknown e) es.length (inferList prog env · es)
  | a => inferExpr prog env .unknown a
  termination_by e => (sizeOf e, 2)

/-- Infers inside each of the expressions `es`, expected to have the types
`exps` in order, or `unknown` past their end. -/
def inferList (prog : Program) (env : TyEnv) (exps : List Ty) :
    List Expr → List (Expr × Option Ty)
  | [] => []
  | e :: es => inferExpr prog env (exps.headD .unknown) e :: inferList prog env exps.tail es
  termination_by es => (sizeOf es, 2)
end

end MojoGrimoire.Parse
