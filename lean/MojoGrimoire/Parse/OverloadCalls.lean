import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.MemoryResults
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.MemberOperands
import MojoGrimoire.Parse.NamedBraces
import MojoGrimoire.Parse.SpreadLanes

/-!
The call of a name with several declarations, once its arguments are inferred:
what each argument is for the choice (`MojoGrimoire.Check.pickOverload`), and
the call of the declaration that the choice gives. The names themselves are in
`MojoGrimoire.Parse.Overloads`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The elements of the argument `e` when it is a list literal with no type
of its own. -/
def untypedList : Expr → Option (List Expr)
  | .list .unknown es | .withDrops (.list .unknown es) _ _ _ => some es
  | _ => none

/-- The name of the overloaded functions that the value `e` names, of which the type expected
tells one. -/
def overloadedName? : Expr → Option Name
  | .funRef f => if isAmbiguousName f then some (markedBaseName f) else none
  | _ => none

/-- Whether the elements `es` of a list literal are lanes of a vector or a number of the type `u`: how many
there are, and whether a fraction is one of them, only a call that runs tells (#2507). -/
def TyEnv.fillsLanes (prog : Program) (env : TyEnv) (es : List Expr) (u : Ty) : Bool :=
  u.vector?.any fun v => es.all fun e => literalNumber e && v.lane != .bool || env.leafTy prog e == some (.num v.lane) ||
    (v.lane == .bool && env.leafTy prog e == some .bool)

/-- Whether `e` is what braces with keys and values, or with several elements, stand for (`Parse.dictLiteral`,
`Parse.setValue`): among overloads such a literal counts as a list literal does (#1917). -/
def isElementBraces : Expr → Bool
  | .call f args =>
    let m := (calleeMethod f).map (·.2.1)
    m == some literalMethod && args.length == 2 || m == some "$of" && f.startsWith "SetLiteral["
  | _ => false

mutual
/-- Whether the type of each element of the literal `e`, at any depth, but
of a literal with no type of its own, is known (`TyEnv.leafTy`): an
element that has none, as one with an error has, is reported first. -/
def TyEnv.knownLeaves (prog : Program) (env : TyEnv) : Expr → Bool
  | .list .unknown es => env.knownLeavesAll prog es
  | .list _ _ => true
  | e => (env.leafTy prog e).isSome

/-- Whether each of the expressions `es` has `TyEnv.knownLeaves`. -/
def TyEnv.knownLeavesAll (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => true
  | e :: es => env.knownLeaves prog e && env.knownLeavesAll prog es
end

/-- Whether the `__call__` of a value of the type `t` returns a reference. -/
def calledForReference (prog : Program) (t : Option Ty) : Bool :=
  (declaredMethod prog t "__call__").any (·.2.origin.isSome)

/-- Whether the expression `e` is a call that returns a reference. The call of a variable, or of another value,
is one of the method of its type that inference puts there. -/
def TyEnv.refResult (prog : Program) (env : TyEnv) : Expr → Bool
  | .call f _ =>
    let f := calleeName ((boundName? f).getD f)
    match env.lookup f with
    | some t => calledForReference prog (some t)
    | none => (callSig prog f).toOption.any (·.origin.isSome)
  | .method p m args =>
    let m := calleeName ((boundName? m).getD m)
    match env.placeTy prog p, p with
    | some t, _ => (methodSig prog t m args.length).toOption.any (·.origin.isSome)
    -- `S.m(r, …)` names the method by its struct.
    | none, .var s => (env.lookup s).isNone && (findStruct prog s).isSome &&
      (callSig prog (methodCallee s m)).toOption.any (·.origin.isSome)
    | none, _ => false
  | .callValue _ (.place p) _ => calledForReference prog (env.placeTy prog p)
  | _ => false

/-- Whether a place holds what the inferred `e` of the type `t` gives: a list of views that a method makes is a
value, though its views show what an argument holds (#1820). -/
def TyEnv.inPlace (prog : Program) (env : TyEnv) (e : Expr) (t : Ty) : Bool :=
  e matches .place _ || env.refResult prog e && !(t matches .list (.listIter (.struct "$text") (.view _)))

/-- The receiver of `e` when it is a call of the getter of a struct that
declares a setter too: a subscript that a `mut` parameter takes as a place,
which the setter stores back (#1582). -/
def TyEnv.setterSubscript (prog : Program) (env : TyEnv) : Expr → Option Place
  | .call f (.place p :: _) => match env.placeTy prog p with
    | some (.struct s) =>
      if (calleeMethod f).any (·.1 == s) && lateGetter prog f then some p else none
    | _ => none
  | _ => none

/-- The struct that the getter `fd` of a subscript gives, when it declares
the method `m`: the method is then called with the element as its receiver,
which a `mut` receiver passes as the getter's result, stored back or
returned by reference (#1582). -/
def elementMethod (prog : Program) (fd : FunDecl) (m : Name) : Option Name :=
  match fd.result with
  | .struct s => if (declaredMethod prog (some (.struct s)) m).isSome then some s else none
  | _ => none

/-- What a call knows of the argument `e`, of the type `t`, but which types fit braces
with names (`TyEnv.resArg`): its type, the
form it is passed with, a place that may change being one of a variable
that may (`TyEnv.freePlace`), or an `Int` element of an `Int` of any
variable (`TyEnv.intElemPlace`), and a
call that returns a reference being a place, which may change when what
it points into may (`TyEnv.mutableAt`), and a subscript that a setter
stores back being a place that may change, though the setter may not be able to
(`TyEnv.setterSubscript`); when it is a list literal with
no type of its own, the types it fits (`TyEnv.literalFit`; one it is not
known to fit, it does not); whether it is a constant (`constantArg`); and
the types that it converts to, those of optional values that hold it (#1332)
or of views of it (#1225), those with an initializer that takes it
(#1753), and whether it may change what it shows, when it is a view. -/
def TyEnv.typedArg (prog : Program) (env : TyEnv) (e : Expr) (t : Option Ty) : ResArg :=
  -- A view that a call gives is a value, although it has an origin.
  let given : Expr → ArgForm := fun e => if t.any isView then .value else match e with
    | .call f _ => if let some (fixed, _) := pickArg? f then .place (!fixed) else
      if env.refResult prog e then .place (env.mutableAt prog e) else
      match env.setterSubscript prog e with
      | some _ => .place true
      | none => .value
    | e => if env.refResult prog e then .place (env.mutableAt prog e) else .value
  let form : ArgForm := match e with
    -- The receiver of a method may be a transfer or what a call gives.
    | .transfer _ | .place (.transferred _) => .transfer
    | .place (.deref _ e) => given e
    | .place p => .place (env.freePlace prog p || env.intElemPlace prog p)
    | e => given e
  let listFit := (untypedList e).map fun es u =>
    env.literalFit prog u (.list .unknown es) == some true || env.fillsLanes prog es u
  let listFit := if isElementBraces e then t.map fun t u => u == t else listFit
  -- A literal that is not empty also counts as the type it is where one converts from that.
  let converts (u : Ty) := e != .list .unknown [] && listFit.any (· u)
  let litFit : Option (Ty → Bool) := if startsExpected e then some fun _ => true else
    match overloadedName? e with
    | some f => some fun u => prog.funs.any fun fd => baseName fd.name == f && nameConverts (functionTy prog fd) u
    | none => listFit
  -- A place that only reads becomes no `MutSpan`.
  let fixed (u : Ty) := u matches .listIter _ (.view .changing) && e matches .place _ && !env.mutableAt prog e
  let wraps := fun u => t.any (viewable · u) && !fixed u ||
    (heldTy? prog u).any fun held => t == some .noneType || materialized e t == some held || converts held
  let initializes := fun u => t.any fun t => (implicitInit? prog t u (if (literalAsked? e).isSome then e else .funRef "")).isSome || fillsVector (some t) (literalNumTy? e).isSome u ||
    (match u with
    | .struct s => (findStruct prog s).any fun sd => (initCandidates prog sd).zipIdx.any fun (c, i) =>
        sd.implicitInits.contains i && match c.fd.params with
          | [p] => converts p.ty
          | _ => false
    | _ => false)
  let changes := match t with
    | some (.listIter _ (.view .changing)) => some true
    | some (.listIter _ (.view .reading)) => some false
    | some (.listIter _ (.view .inferred)) => some (env.mutableAt prog e)
    | _ => none
  ⟨t, form, litFit, constantArg e, numLiteral e, fun k => t.any (conformsTo prog · k),
    constantArg e && t != some .noneType && copiedConstant e, wraps, initializes, false, changes, false,
    env.inMemory prog (e, t)⟩

/-- What a call knows of the argument `e`, of the type `t` (`TyEnv.typedArg`). Braces
with names fit the types that have an initializer for what they hold (#1810). A tuple of values with no
names counts as a conversion of them (#1917). -/
def TyEnv.resArg (prog : Program) (env : TyEnv) (e : Expr) (t : Option Ty) : ResArg :=
  let known := env.typedArg prog e t
  if !isUntypedBraces e then known else
    let fits := takesValue prog (fun e => env.typedArg prog e (env.leafTy prog e)) e
    let fits (u : Ty) := fits ⟨.read, "value", u⟩
    { known with litFit := some fun u => !isTupleTy u && fits u, initializes := fun u => isTupleTy u && fits u }

/-- Whether each value in the braces with names `e` has a type, or is such braces too. -/
def TyEnv.knownBraces (prog : Program) (env : TyEnv) : Expr → Bool
  | e@(.call _ es) => if isUntypedBraces e then es.attach.all fun ⟨e, _⟩ => env.knownBraces prog e else e == openMember || (env.leafTy prog e).isSome
  | e => match untypedList e with
    | some es => env.knownLeavesAll prog es
    | none => (env.leafTy prog e).isSome

/-- Each inferred argument and how to reuse it for a parameter. Retype
a literal for the selected type. Reuse an inferred index, unless a
`mut` or `ref` parameter needs the original place instead of a getter; a
subscript of a struct that declares `__getitem__` stays a call of its
getter there too, as with one declaration (`Forms.passed`, #1582).
A literal `[x]` that became the variable `x` of type `Int` stays a literal beside a subscript
read late, since it is built before the plain arguments are read (#1582).
Keep the inferred expressions even for excess arguments (#1405). -/
def TyEnv.reusedArgs (prog : Program) (env : TyEnv) (args : List Expr)
    (typed : List (Expr × Option Ty)) : List (Expr × (Param → Option Expr)) :=
  let late := typed.any (getterOperand prog ·.1)
  List.zipWith (fun a (e, t) => (e, fun prm => if startsExpected e || isUntypedBraces e || (overloadedName? e).isSome then none else match a, e with
    | .list .unknown _, .list .unknown _ =>
      let r := literalArg prm (env.retype prog (t.elim id (fun u t => fromElements t u) (leftToArgument prm.ty)) e).1
      some (if late && !prm.keepsPlace && prm.ty == .int && r matches .place _ then .list .int [r] else r)
    | .place (.index _ i), .call _ [.place p, j] =>
      if !prm.keepsPlace || (declaredMethod prog (env.placeTy prog p) "__getitem__").isSome then some e
      else if i matches .list .. | .withDrops .. | .temp .. then none
      else some (.place (.index p j))
    | .list .., _ | .withDrops .., _ | .temp .., _ => none
    | _, _ => if startsExpected a then none else
      -- A place that holds a view stays that place, whose type names an origin (#1225).
      if prm.keepsPlace && isHeldView prm.ty && e matches .place _ then some e else
      let held := (heldTy? prog prm.ty).bind fun u => wrapped prm.ty u (e, t)
      let r := held <|> converted? prog prm.ty (e, t)
      some ((r.getD (given prm.ty (e, t))).1))) args typed

/-- Whether one of `args` is a literal with no type and another a subscript, so that the literal may be built before
the getter of the other is called (`TyEnv.besideLiterals`). -/
def literalBesideIndex (args : List Expr) : Bool :=
  args.any (· matches .list .unknown _) && args.any (· matches .place (.index ..))

/-- The arguments of a call with one declaration as `TyEnv.reusedArgs` gives them, of which only a literal for an `Int`
parameter is taken as it is: it stays a literal beside a subscript read late (#1582). None where no literal
stands beside a subscript: `typed` infers each argument once more. -/
def TyEnv.besideLiterals (prog : Program) (env : TyEnv) (args : List Expr) (typed : Thunk (List (Expr × Option Ty))) :
    List (Expr × (Param → Option Expr)) :=
  if !literalBesideIndex args then [] else
  List.zipWith (fun a (e, reuse) => (e, fun prm =>
    if a matches .list .unknown _ && prm.ty == .int && !prm.keepsPlace then reuse prm else none)) args (env.reusedArgs prog args typed.get)

/-- The name of the one candidate for a method of a vector that is an operation
on it. -/
def vectorMark : Name := "$vector"

/-- The declarations that a call of the method `m` of a value of the type `t`
may be of (`methodCandidates`), or the mark of an operation on vectors
(`vectorMark`). -/
def valueCandidates (prog : Program) (t : Ty) (m : Name) : List Candidate :=
  if (isVectorMethod m && t.vector?.isSome) || ((takesLanes m || isSpreadMove m || helperMethods.contains m) && isPointer t) then [{ name := vectorMark, fd := ⟨m, [], t, [], none, false⟩ }]
  else methodCandidates prog t m

/-- The operation on vectors that the method `m` is on the first of `args`,
its receiver, with the others (`vectorMethod`). -/
def vectorMethodCall (prog : Program) (m : Name) : List (Expr × Option Ty) → Option (Expr × Option Ty)
  | (.place (.deref _ a), t) :: rest => spreadLanes m (a, t) rest <|> pointerLanes m (a, t) rest <|> pointerHelper prog m (.place (.deref "$refPointer" a), t) rest <|> vectorMethod m (a, t) rest
  | self :: rest => spreadLanes m self rest <|> pointerLanes m self rest <|> pointerHelper prog m self rest <|> vectorMethod m self rest
  | [] => none

/-- The call of the overloaded name `f` among the declarations `cands`,
with the typed arguments `args`, a method's receiver first: the call of
the declaration that fits best (`pickOverload`), by its internal name,
with the arguments that `argsFor` infers for its parameters, and the
call's result; or the call of `noMatchName f` or `ambiguousName f` when
none fits or two fit equally well. `build` makes the call of a name.
None when `f` is not overloaded, or when an argument has no type, as an
argument with an error has, which the call then reports first: a list
literal with no type of its own counts by its elements
(`TyEnv.knownLeaves`), so that `[]` and `[[], [1]]` are chosen for, and a member
`.c` of the type that is expected fits every parameter (`startsExpected`). -/
def TyEnv.overloadCall (prog : Program) (env : TyEnv) (cands : List Candidate) (f : Name)
    (args : Thunk (List (Expr × Option Ty))) (method : Bool)
    (argsFor : List Param → List Expr) (build : Name → List Expr → Expr) :
    Option (Expr × Option Ty) :=
  if let some r := if cands.any (·.name == vectorMark) then vectorMethodCall prog f args.get else none then some r else
  if cands.length < 2 || args.get.any (fun (e, t) =>
      match untypedList e with
      | some es => !env.knownLeavesAll prog es
      | none => t.isNone && !startsExpected e && (overloadedName? e).isNone && !(isUntypedBraces e && env.knownBraces prog e)) then none else
    let rest := if method then args.get.tail else args.get
    -- Which function is meant is asked before what a member with no type is.
    let written := fun (e, _) => if startsExpected e || isUntypedBraces e || (overloadedName? e).isSome then .int 0 else e
    match pickOverload prog (args.get.map fun (e, t) => env.resArg prog e t) cands method with
    | .one c =>
      let sig := funSig c.fd method
      some (build c.name (argsFor sig.params), some sig.result)
    | .noneFit => some (build (noMatchName f) (rest.map written), none)
    | .ambiguous => some (build (ambiguousName f) (rest.map written), none)

/-- The call of the method `m` of the struct `s` with the receiver `recv`
and arguments inferred as `typed`, and by `argsFor` for the parameters
after the receiver: the call of the overload that fits best, or of its one
declaration. -/
def TyEnv.elementCall (prog : Program) (env : TyEnv) (s m : Name) (recv : Expr)
    (typed : Thunk (List (Expr × Option Ty)))
    (argsFor : List Param → List Expr) : Expr × Option Ty :=
  let build := fun n as => Expr.call (methodCallee s n) (recv :: as)
  match env.overloadCall prog (valueCandidates prog (.struct s) m) m
      (Thunk.mk fun _ => (recv, some (.struct s)) :: typed.get) true
      (fun ps => argsFor ps) build with
  | some r => r
  | none =>
    let sig := (declaredMethod prog (some (.struct s)) m).map fun (_, fd) => funSig fd true
    (build m (argsFor (sig.elim [] (·.params))), sig.map (·.result))

/-- The call that `a in b` is, where `b` is of the struct `s`, which declares `__contains__` several times: the overload
that fits `a` best, with `a` first, as it is written. `expecting` gives `a` where its type is expected. -/
def TyEnv.searchCall (prog : Program) (env : TyEnv) (s : Name) (a b : Expr × Option Ty)
    (expecting : Ty → Expr) :
    Option (Expr × Option Ty) :=
  env.overloadCall prog (valueCandidates prog (.struct s) "__contains__") "__contains__" (Thunk.mk fun _ => [b, a]) true
    (fun ps => ps.map (expecting ·.ty)) fun n es =>
      if n == noMatchName "__contains__" then
        .method (match b.1 with | .place p => p | e => .deref "$refView" e) n (es.map borrowedTransfer)
      else .call (methodCallee s n true) (es.map borrowedTransfer ++ [borrowedTransfer b.1])

end MojoGrimoire.Parse
