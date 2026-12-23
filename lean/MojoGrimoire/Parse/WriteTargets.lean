import MojoGrimoire.Parse.RefCalls
import MojoGrimoire.Parse.InferExpr

/-!
What a write evaluates once, before its value. An augmented assignment
`p += e` is read as `p = p + e`, which names `p` twice, while the compiler
evaluates the indices of `p` once (#1134, #1538). So an index that runs a
call is saved in a variable first (`bindTarget`), and the read and the
write both use the variable. A call that returns the reference in which the
target lies is saved in the same way (#83).

When no index runs a call, each stays where it is, since evaluating it
again has no effect of its own. So does a constant, and a place that is the
index of a subscript read late, of an `Int` or of a struct with a getter and
a setter, which the compiler reads after the value. A subscript read late
in such an index stays too, so its getter runs twice, with the element's
getter and with its setter, while the calls in it are saved (#1577, #1582).
Through a getter and a setter whose element is an `Int`, `p op= e` is
`p = p op e`, inferred so, with the getter's read of the element then made
a literal of one `Int`, which is read after the value, and the value
inferred on its own, so that only the operator of the `Int` applies
(`lateStore`).
So does every index of a target with an error, unless a call in the
target returns a reference, so that the check of the assignment reports the
same error as without a call.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether evaluating the inferred place `p` runs a call. -/
def placeRunsCall : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => placeRunsCall p
  | .index p i => placeRunsCall p || exprRunsCall i
  | .deref .. => true

/-- Whether evaluating the inferred expression `e` runs a call, as a
subscript of a struct and an operator of one do too. -/
def exprRunsCall : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => placeRunsCall p
  | .unary _ a | .temp _ a | .withDrops a .. => exprRunsCall a
  | .binary _ a b => exprRunsCall a || exprRunsCall b
  | .list _ es | .listInit _ es => anyRunsCall es
  | .call .. | .callValue .. | .method .. => true

/-- Whether evaluating one of the inferred expressions `es` runs a call. -/
def anyRunsCall : List Expr → Bool
  | [] => false
  | e :: es => exprRunsCall e || anyRunsCall es
end

/-- The outer call that supplies the target location. Calls in indices
are separate operands of the subscript and stay there. -/
def targetCall : Place → Option (Name × Expr)
  | .deref x e => some (x, e)
  | .var _ => none
  | .field p _ | .index p _ | .transferred p => targetCall p

/-- Whether a subscript of the place `p` is read late: `p` is a number, or a
struct that declares `__getitem__` and `__setitem__`, whose getter reads the
element and whose setter writes it, each taking the index as an argument. -/
def lateBase (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  let t := env.placeTy prog p
  t.any (·.isNum) || ((declaredMethod prog t "__getitem__").isSome &&
    (declaredMethod prog t "__setitem__").isSome)

/-- Whether each index in the place `p` is an `Int`, or a key of any type
that a struct's getter and setter take (`lateBase`), which is saved with its
own type (`saveLate`). -/
def intIndices (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ | .deref .. => true
  | .field p _ | .transferred p => intIndices prog env p
  | .index p i => intIndices prog env p && (lateBase prog env p && !(env.placeTy prog p).any (·.isNum) ||
      (inferExpr prog env .int i).2 matches some (.num (.int _)))

/-- Whether `p op= e` reads and writes the element `p` through a getter and a
setter: `p` is a subscript read late (`lateBase`) whose element is a number,
and whose getter does not return a mutable reference, through which the
element is changed in place, with no setter (#1582). -/
def lateElement (prog : Program) (env : TyEnv) : Place → Bool
  | p@(.index q i) =>
    let get := Expr.method q "__getitem__" [i]
    lateBase prog env q && (inferExpr prog env .unknown (.place p)).2.any (·.isNum) &&
      !(env.refResult prog get && env.mutableAt prog get)
  | _ => false

/-- Whether the augmented assignment to `p` saves its indices although no
call supplies a place in `p`: one of them runs a call, and the target has a
type and no index of a wrong type. A struct's operator method takes the
place `p` once, so its indices stay. A subscript read `late` of an `Int`
element has the type of its getter (`lateElement`). -/
def savesIndices (prog : Program) (env : TyEnv) (late : Bool) (p : Place) : Bool :=
  let q := inferPlace prog env p
  let valued := match q.ty with
    | none | some (.struct _) => false
    | some _ => true
  (valued || late) && placeRunsCall q.place && intIndices prog env p

/-- Whether the place `p` lies in an element of a list or an array, which a
reference can name. The element of an `Int` has no memory origin, nor has a
subscript of a struct read late. -/
def inElement (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ | .deref .. => false
  | .field p _ | .transferred p => inElement prog env p
  | .index p _ => !lateBase prog env p

/-- What the write does with the expression `e` in an index that it reads
late (`LateSave`): it walks into a place and a subscript read late, keeps
what runs no call, and saves any other once. -/
def lateSave (prog : Program) (env : TyEnv) (e : Expr) : LateSave :=
  let (e', t) := inferExpr prog env .int e
  match e, e' with
  | .place _, .place _ => .walk
  | .place _, .call f _ => if lateGetter prog f then .walk else .byValue (t.getD .int)
  | _, _ => if !exprRunsCall e' then .keep
    else if env.refResult prog e' then .byRef else .byValue (t.getD .int)

/-- Whether `p[i]` is a place that the getter of the struct `p` returns by
reference. A struct that has a setter too is left to the read and the write
(#1577). -/
def getsReference (prog : Program) (env : TyEnv) (p : Place) (i : Expr) : Bool :=
  match env.placeTy prog p with
  | some t => (declaredMethod prog t "__setitem__").isNone &&
      env.refResult prog (.method p "__getitem__" [i])
  | none => false

/-- Whether a subscript in the place `p`, outside its indices, has a getter
that returns a reference and no setter (`getsReference`), under a field or
an element too (#1582). -/
def refSubscript (prog : Program) (env : TyEnv) : Place → Bool
  | .field p _ | .transferred p => refSubscript prog env p
  | .index p i => getsReference prog env p i || refSubscript prog env p
  | .var _ | .deref .. => false

mutual
/-- The place `p` with each subscript whose getter returns a reference, in
`p` or in an index that a write reads late, as a call of that getter, whose
result has a name that starts with `key`. -/
def getterCalls (prog : Program) (env : TyEnv) (key : Name) : Place → Place
  | .field p f => .field (getterCalls prog env key p) f
  | .index p i =>
    let q := getterCalls prog env (key ++ "$") p
    if getsReference prog env q i then .deref ("$got" ++ key) (.method q "__getitem__" [i])
    else if lateBase prog env q then .index q (getterCallsIn prog env (key ++ "$i") i)
    else .index q i
  | .transferred p => .transferred (getterCalls prog env key p)
  | p => p

/-- The late index `i` with the getters in it as calls. -/
def getterCallsIn (prog : Program) (env : TyEnv) (key : Name) : Expr → Expr
  | .place p => .place (getterCalls prog env key p)
  | .list .unknown [e] => .list .unknown [getterCallsIn prog env key e]
  | e => e
end

/-- Whether the place `p` has an index that is not a constant. -/
def variableIndex : Place → Bool
  | .var _ | .deref .. => false
  | .field p _ | .transferred p => variableIndex p
  | .index p i => (constInt i).isNone || variableIndex p

/-- Whether the index `i` of the place `p` is not saved: a constant, or a
place that the write reads late, that runs no call and whose own indices are
constants, as an index of a place is read (`placeIndex`). Of any other late
place, what is evaluated before the value is saved (`saveLate`). -/
def indexStays (prog : Program) (env : TyEnv) (p : Place) (i : Expr) : Bool :=
  (constInt i).isSome || (lateBase prog env p && match placeIndex (intIndex .int (inferExpr prog env .int i)) with
    | .place q => !placeRunsCall q && !variableIndex q
    | e => !exprRunsCall e)

/-- The value `p op e` stored into an element that a getter reads, built as
`p op= e` into an `Int` builds it, with only the operator of the `Int`: the
element, as inference read it, as a literal of one `Int`, which is read after
the value, and the value `e` inferred on its own, never an operand of a method
of its type (#1582). For an element of another number type, the value is made
first (`bindWrite`). -/
def elementAfterValue (prog : Program) (env : TyEnv) (op : BinOp) (e : Expr) : Expr → Expr
  | .binary _ a _ | .call _ (a :: _) =>
    let t := ((env.leafTy prog a).filter (·.isNum)).getD .int
    let rhs := inferExpr prog env (if e matches .list .. then t else .unknown) e
    .binary op (if t == .int then .list t [a] else a) (balanced op (a, some t) rhs).2.1
  | v => v

mutual
/-- The inferred `e` with each saved index (`saveLate`), which stands for
the temporary of its call, moved into a `var` parameter of a method: the
first such call uses the temporary up, so a later use of it is
uninitialized (#1582). -/
def movedKeys (prog : Program) : Expr → Expr
  | .call g args =>
    let prms := match calleeMethod g with
      | some (s, m, _) => ((declaredMethod prog (some (.struct s)) m).map (·.2.params)).getD []
      | none => []
    .call g (movedArgs prog prms args)
  | .place p => .place (movedPlace prog p)
  | .transfer p => .transfer (movedPlace prog p)
  | .copy p => .copy (movedPlace prog p)
  | .method p m args => .method (movedPlace prog p) m (movedArgs prog [] args)
  | .unary op a => .unary op (movedKeys prog a)
  | .binary op a b => .binary op (movedKeys prog a) (movedKeys prog b)
  | .list t es => .list t (movedArgs prog [] es)
  | .listInit t es => .listInit t (movedArgs prog [] es)
  | .withDrops e pre early post => .withDrops (movedKeys prog e) pre early post
  | .temp x a => .temp x (movedKeys prog a)
  | .callValue t c args => .callValue t (movedKeys prog c) (movedArgs prog [] args)
  | e => e

/-- The arguments `args` passed to `prms` (`movedKeys`). -/
def movedArgs (prog : Program) : List Param → List Expr → List Expr
  | prm :: prms, .place (.var x) :: args =>
    (if prm.conv == .owned && x.startsWith "$index" then .transfer (.var x) else .place (.var x)) ::
      movedArgs prog prms args
  | prms, a :: args => movedKeys prog a :: movedArgs prog prms.tail args
  | _, [] => []

/-- The place `p` with its indices as `movedKeys` gives them. -/
def movedPlace (prog : Program) : Place → Place
  | .field p f => .field (movedPlace prog p) f
  | .index p i => .index (movedPlace prog p) (movedKeys prog i)
  | .transferred p => .transferred (movedPlace prog p)
  | .deref x e => .deref x (movedKeys prog e)
  | p => p
end

/-- The inferred store of `p op= e` into an element that a getter reads and a
setter writes, as `p = p op e` assigned or passed to the setter, with the value
built as `elementAfterValue` builds it, and each saved key moved into a `var`
parameter (`movedKeys`). -/
def lateStore (prog : Program) (env : TyEnv) (op : BinOp) (e : Expr) : Stmt → Stmt
  | .assign p v => .assign (movedPlace prog p) (movedKeys prog (elementAfterValue prog env op e v))
  | .expr (.call f args) => .expr (movedKeys prog
      (.call f (args.dropLast ++ (args.getLast?.map (elementAfterValue prog env op e)).toList)))
  | s => s

/-- The struct of the subscript `p` whose element `p op= e` changes in place
through its getter's result, passed `mut` to the element's in-place operator
(#1582), and the type of that element: `p` is a subscript of a struct that
declares `__getitem__` and `__setitem__` (`lateBase`), and not
`lateElement`, or one whose getter alone returns a reference that may change
(`refElement`). -/
def inPlaceStruct (prog : Program) (env : TyEnv) : Place → Option (Name × Option Ty)
  | p@(.index q _) => match env.placeTy prog q with
    | some (.struct s) => if (lateBase prog env q || refElement prog (methodCallee s "__getitem__"))
        && !lateElement prog env p
      then some (s, (inferExpr prog env .unknown (.place p)).2) else none
    | _ => none
  | _ => none

/-- The inferred `p op= e` through the getter of the struct `s`, whose
element has the type `t` (`inPlaceStruct`), from the inferred store
`p = p op e`, a call of the setter with the receiver `q` and the index `i`:
the element's in-place operator, a String's, a struct's or else a number's
(`MojoGrimoire.Check.numInPlace`), takes the getter's call `mut`, which
gives the reference it returns or the temporary that the setter stores
back, and the value `e` inferred on its own. -/
def inPlaceThrough (prog : Program) (env : TyEnv) (s : Name) (t : Option Ty) (op : BinOp)
    (e : Expr) (st : Stmt) : Stmt := match st with
  | .expr (.call _ [.place q, i, _]) | .assign (.index q i) _ =>
    let g := Expr.call (methodCallee s "__getitem__") [.place q, i]
    match t with
    | some .string | some (.str _) =>
      if op == .add then .expr (stringCall "+=" g [(inferExpr prog env .string e).1]).1
      else .expr (.call (textMulInPlace (t matches some (.str _))) [g, (inferExpr prog env .unknown e).1])
    | some (.struct u) =>
      let m := inPlaceMethod op
      let prms := ((declaredMethod prog t m).map (·.2.params.tail)).getD []
      .expr (.call (methodCallee u m) (g :: inferArgs prog env prms [e]))
    | t =>
      let t := (t.filter (·.isNum)).getD .int
      let rhs := (balanced op (g, some t) (inferExpr prog env (if e matches .list .. then t else .unknown) e)).2
      match t, rhs.2 with
      | .num k, some (.num u) => .expr (.call (numInPlace k op (if op == .pow then u else k)) [g, rhs.1])
      | .num k, _ => .expr (.call (numInPlace k op k) [g, rhs.1])
      | _, _ => st
  | st => st

/-- Save the call's location before a write: a subscript whose getter
returns a reference, and whose struct has no setter (`getsReference`), is
a call of that getter (`getterCalls`), located before the value, also
under a field or an element (`refSubscript`, #1582). A conditional that names
one of two places is located first too (#1753).
An augmented assignment also saves computed indices for the read and write. Their names end in the
number of names in scope, which each saved index increases, so that no two
in a block are the same. With them comes what the inferred store then needs:
`lateStore` into an element that a getter reads (`lateElement`), and
`inPlaceThrough` into one that changes in place (`inPlaceStruct`). -/
def bindTarget (prog : Program) (env : TyEnv) : Stmt → Option (List Stmt × Stmt × (Stmt → Stmt))
  | .assign p rhs => do
    let p := if refSubscript prog env p
      then getterCalls prog env (toString env.vars.length) p else p
    let (x, e) ← targetCall p
    guard (e matches .call "$if" _ || env.refResult prog e)
    pure ([.refDecl x e], .assign (rebase (.var x) p) rhs, id)
  | .expr (.call f [.place p, rhs]) => do
    let (_, op) ← augOps.find? (·.1 == f)
    let late := lateElement prog env p
    let through := inPlaceStruct prog env p
    let (store, after) : (Place → Stmt) × (Stmt → Stmt) := if late
      then (fun q => .assign q (.binary op (.place q) rhs), lateStore prog env op rhs)
      else if let some (s, t) := through
      then (fun q => .assign q (.binary op (.place q) rhs), inPlaceThrough prog env s t op rhs)
      else (fun q => .expr (.call f [.place q, rhs]), id)
    if (p.refCalls []).head?.any fun (_, e) => !(e matches .call "$if" _) && !env.refResult prog e then none
    let key := match (p.refCalls []).head? with
      | some (x, _) => some x
      | none => if savesIndices prog env late p then some (toString env.vars.length) else none
    match key with
    | none => if late || through.isSome then pure ([], store p, after) else none
    | some key =>
      let generic := fun q => genericIndexArg (env.placeTy prog q) "__getitem__"
      let (bindings, q, _) := saveDestination key generic (inElement prog env)
        (indexStays prog env) (lateBase prog env) (lateSave prog env) (getterCalls prog env key p)
      pure (bindings, store q, after)
  | _ => none

/-- `bindTarget` of the write `s`, which saves the value too, after the
destination, when that is an element read late (`lateElement`) of another
number type than `Int` and the value runs a call (#1813). -/
def bindWrite (prog : Program) (env : TyEnv) (s : Stmt) : Option (List Stmt × Stmt × (Stmt → Stmt)) :=
  let first := match s with
    | .expr (.call f [.place p, rhs]) =>
      if augOps.any (·.1 == f) && lateElement prog env p &&
          (inferExpr prog env .unknown (.place p)).2 != some Ty.int && exprRunsCall (inferExpr prog env .unknown rhs).1
      then some (f, p, rhs) else none
    | _ => none
  match first with
  | some (f, p, rhs) =>
    let h := "$value" ++ toString env.vars.length
    (bindTarget prog env (.expr (.call f [.place p, .place (.var h)]))).map fun (bindings, store) =>
      (bindings ++ [Stmt.decl h .unknown (some rhs)], store)
  | none => bindTarget prog env s

mutual
/-- The literal `e` that initializes a value of a known type where it
stands, in a declaration, an assignment, a `return` or a discard
`_: t = e`; `source` is the literal as written. The compiler reads each element in its turn there, a
subscript read late too (#1421), as `eagerValue` does. An element written
`[x]`, which inference replaced by its `Int` element `x`, is a literal
again, built in its turn (#1397). -/
def eagerElems (prog : Program) (source : Expr) : Expr → Expr
  | .list t es => .list t (eagerList prog (match source with | .list _ ss => ss | _ => []) es)
  | .call f es => match source with
    | .list _ ss => .call f (if f.startsWith vectorPrefix then eagerList prog ss es else es)
    | _ => .call f es
  | e => e

/-- Each element of `es` as `eagerElems` says, written as in `sources`. -/
def eagerList (prog : Program) (sources : List Expr) : List Expr → List Expr
  | [] => []
  | .list t xs :: es =>
    eagerElems prog (sources.headD (.list t xs)) (.list t xs) :: eagerList prog sources.tail es
  | e :: es =>
    let v := eagerValue prog e
    (if sources.head? matches some (.list .unknown [_]) && !(v matches .num _) then .list .int [v] else v) ::
      eagerList prog sources.tail es
end

/-- The value `e`, written `source`, that initializes a value of the type
`t` where it stands: its literals are read as `eagerElems` says when `t`
takes a literal. -/
def standing (prog : Program) (t : Ty) (source e : Expr) : Expr :=
  match t with
  | .list _ | .array .. | .num _ => eagerElems prog source e
  | t => if (t.lanes?).isSome then eagerElems prog source e else e

/-- The value `e`, written `source`, that an element of an `Int` takes. A
literal `[x]` of type `Int` stays one: it is an operation, which is done
with what it reads before the setter reads the index (#1538). -/
def keptLiteral (source e : Expr) : Expr :=
  match source, e with
  | .list .unknown [_], .list .. | .list .unknown [_], .num _ => e
  | .list .unknown [_], e => .list .int [e]
  | _, e => e

end MojoGrimoire.Parse
