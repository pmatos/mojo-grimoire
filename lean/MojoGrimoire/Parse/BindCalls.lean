import MojoGrimoire.Parse.MathTraits
import MojoGrimoire.Parse.FunctionBrackets
import MojoGrimoire.Parse.Subscripts
import MojoGrimoire.Parse.IteratorNames
import MojoGrimoire.Parse.GenericValues
import MojoGrimoire.Parse.NamedMembers
import MojoGrimoire.Parse.MethodBrackets
import MojoGrimoire.Parse.Expr
import MojoGrimoire.Parse.WholeValues
import MojoGrimoire.Parse.VariadicValues
import MojoGrimoire.Parse.BracketedIterators

/-!
The binding of the arguments of every call in a statement (#1740), inner
calls first, before the statement is inferred.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The operation `a op b`, whose own calls are bound. An operator gives its
operand by position, so a method of the left one that takes it by its name
alone lacks it. `and` and `or` call no method with their right operand. -/
def bindBinary (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr) : Expr :=
  if prog.markers.isEmpty && !inBraces b || op == .and || op == .or then .binary op a b else
  let ty := (inferExpr prog env .unknown a).2
  let b := openOperand prog ty (binaryMethod op) b
  match ty with
  | some (.struct s) => match methodCallees prog s (binaryMethod op) with
    | [c] => match bindArgs (c.params.map (·.2)) [none, none] with
      | .error why => .call (misboundCallee why) [a, b]
      | .ok _ => .binary op a b
    | _ => .binary op a b
  | _ => .binary op a b

/-- Whether a subscript of one index by position may not be the plain call
of a getter with it: some function has a default value or a marker. -/
def bindsIndex (prog : Program) : Bool := !prog.markers.isEmpty || !prog.defaults.isEmpty

/-- Whether the place `p` is a value that a call gives, whose struct has a static
`__getitem__`, which does not take it (#2047). -/
def staticGetter (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  match p with
  | .deref .. => match (inferBase prog env p).ty with
    | some (.struct s) => (findStruct prog s).any (·.statics.contains "__getitem__")
    | _ => false
  | _ => false

/-- The arguments in the brackets of the callee `f`, if it is `g[…]`, such as
`sort[…]`, read from the text of its name as from a program's. -/
def bracketsOf (g f : Name) : Option (List BracketArg) := do
  guard (f.startsWith (g ++ "["))
  let toks ← (lex f).toOption
  let n := 10 * toks.length + 100
  let read : P (List BracketArg) := do
    let _ ← next
    expectSym "["
    bracketArgs (expr n) (annotation n) n
  (read.run (textState f toks)).toOption.map (·.1)

/-- The call `sort[brackets](args)`, whose own calls are bound: the brackets give
`stable`, whether equal elements keep their order, and `T`, the type of the
elements, each by keyword. -/
def bindSort (prog : Program) (env : TyEnv) (brackets : List BracketArg) (args : List Expr) : Expr :=
  let elements := do
    let span ← (args.map splitKeyword).find? (·.1 == some "span") <|> args.head?.map splitKeyword
    match (inferExpr prog env .unknown span.2).2 with
    | some (.list t) | some (.array t _) => some t
    | _ => none
  let fits := brackets.all fun
    | (some "stable", .bool _) => true
    | (some "T", .call "$type" [.list t []]) => elements == some t
    | (some "T", t) => elements.any fun u => (typeArgTy prog (typeArgText t)).toOption == some u
    | _ => false
  match bindCall prog env "sort" args with
  | .call "sort" vs =>
    if !fits then .call (noMatchName "sort") vs
    else if brackets.any fun g => g.1 == some "stable" && g.2 matches .bool true then
      .call (givenCallee ["stable"] "sort") (vs ++ [.bool true])
    else .call "sort" vs
  | e => e

/-- The function `f` of `std.bit` that turns bits with the count `k` in
brackets, a whole number (#1906). -/
def turnFunction (prog : Program) (env : TyEnv) (f : Name) (k : Expr) : Option (Name × Expr) := do
  guard (turnFunctions.contains f && prog.imported.contains f && (env.lookup f).isNone)
  guard (k matches .int _ | .unary .neg (.int _))
  pure (f, k)

/-- What the callee `f` is when it has the form `rotate_bits_left[shift=3]`
(`turnFunction`). -/
def turnCall (prog : Program) (env : TyEnv) (f : Name) : Option (Name × Expr) :=
  turnFunctions.findSome? fun g => do
    let [(some "shift", k)] ← bracketsOf g f | none
    turnFunction prog env g k

/-- The call of `prefetch` for writing, `prefetch[params=True](args)`, whose own calls are
bound: the last argument says that the pointer has to allow it. -/
def bindPrefetch (prog : Program) (env : TyEnv) (args : List Expr) : Expr :=
  match bindCall prog env "prefetch" args with
  | .call "prefetch" vs => .call (givenCallee ["params"] "prefetch") (vs ++ [.bool true])
  | e => e

/-- The call of the function `f` that turns bits by the count `k` on the
arguments `args`, whose own calls are bound. -/
def bindTurn (prog : Program) (env : TyEnv) (f : Name) (k : Expr) (args : List Expr) : Expr :=
  match bindCall prog env f args with
  | .call g vs => if g == f then .call (givenCallee ["shift"] f) (vs ++ [k]) else .call g vs
  | e => e

/-- The struct of the program that the type `t` is, whose own methods a loop
over it calls. The library's types have loops of their own. A type parameter bounded by no
trait that a loop asks for has none of these methods. -/
def ownIterable? (prog : Program) (t : Ty) : Option StructDecl := do
  let .struct s := t | none
  let g := (genericOf? s).getD s
  guard ((rangeType? t).isNone && !s.startsWith "$" && !isTupleName s && !isTraitName prog s)
  guard (!(preludeStructs ++ ["Set", "Path", "DictEntry"]).contains g)
  let sd ← findStruct prog s
  guard (!sd.archetype || (findMethod sd "__iter__").isSome || !["Iterable", "IterableOwned"].any (conformsTo prog t))
  pure sd

/-- The place of the receiver of `__iter__` or `__next__` that is called on the value of `e`. -/
def iteratedPlace (x : Name) : Expr → Place
  | .place p => p
  | .transfer p => .transferred p
  | e => .deref x e

/-- The method call that `iter(a)` or `next(a)`, the call of `f` with the operands
`args`, is when `a` is a struct of the program that conforms to the trait which the
function asks for (#2047). An iterator that `next` takes must be a place that may
change. -/
def askedMethod? (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Option Expr := do
  guard (builtinIteration prog f && (env.lookup f).isNone)
  let [a] := args | none
  let (x, a) := splitKeyword a
  guard (x.all (· == if f == "next" then "iterator" else "iterable"))
  let t ← (inferExpr prog env .unknown a).2
  let _ ← ownIterable? prog t
  guard (f != "next" || env.mutableAt prog a)
  guard (conformsTo prog t (if f == "next" then "Iterator" else "Iterable"))
  let p := iteratedPlace ("$ref$" ++ f) a
  if f != "next" then return bindMethod prog env p "__iter__" []
  if isIteratorTy t then return .method p "$next" []
  let given := bindMethod prog env p "__next__" []
  -- `next` moves the element once more than `__next__` does.
  return if declaresInit prog false then .method (.transferred (.deref "$refNext" given)) "$takeFirst" [] else given

/-- The place and the method that the call `p.m(…)` calls: when `m` is a field whose struct has a `__call__`
that takes any number of arguments, that method of `p.m` (#1917). -/
def calledField (prog : Program) (env : TyEnv) (p : Place) (m : Name) : Place × Name :=
  let same := (p, m)
  if (boundName? m).isSome || !prog.structs.any (·.fields.any (·.1 == m)) then same else
  match (inferPlace prog env p).ty with
  | some t@(.struct s) =>
    if (declaredMethod prog (some t) m).isSome || (viewCallees prog [] s m).length != 0 then same else
    match declaredMethod prog (fieldOf prog t m).toOption "__call__" with
    | some (u, fd) => if fd.params.any (isPack ·.name) || ((prog.markers.lookup (u ++ ".__call__")).bind (·.keywords)).isSome then
        (.field p m, "__call__") else same
    | none => same
  | _ => same

/-- Whether `e`, whose own calls are bound, is an element that is a function (`TyEnv.elements`): a name that has
one, or what `next` gives. -/
def TyEnv.isElement (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .place (.var x) | .transfer (.var x) => env.elements.contains x
  | .method _ m _ => (m == "$next" || m == "__next__") && (inferExpr prog env .unknown e).2.any standsApart
  | _ => false

/-- The call of the value `c`, whose own calls are bound, as are those of its
arguments `args`: of the method `__call__` when its struct has several, one with
parameters in brackets, a static one, one that returns a reference, or one that may be
left an argument (#2047), and else of
the value (`bindReceiver`, `bindCall`). -/
def bindCalled (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Expr :=
  if env.isElement prog c then .callValue .int (.int 0) [] else
  let t := (inferExpr prog env .unknown c).2
  let cs := match t with
    | some (.struct s) => methodCallees prog s "__call__"
    | _ => []
  if cs.length > 1 || (genericMethod prog t "__call__").isSome || cs.any (fun c =>
      c.cand.static || c.cand.fd.origin.isSome || c.params.any (·.2.default.isSome)) then
    let p := match c with
      | .place p => p
      | c => .deref "$refCalled" c
    bindMethod prog env p "__call__" args
  else match c with
    | .place (.var f) => bindCall prog env f args
    | c => bindReceiver prog env c args

/-- The value `e` where one of a function type is taken, which an element that is a function is not. -/
def TyEnv.asFunction (prog : Program) (env : TyEnv) (e : Expr) : Expr :=
  if env.isElement prog e then .call chainMisfit [] else e

/-- The call or the literal `e`, whose operands are bound. -/
def bindMade (prog : Program) (env : TyEnv) : Expr → Expr
  | .call "len" [e] => bindCall prog env "len" [e.given]
  | .call f args =>
    if f.startsWith "`mlir" then .call f args else
    -- An element that is a function has no `__call__`, whatever its arguments are.
    if env.elements.contains f then .callValue .int (.int 0) [] else
    let declared := (findFun prog f).isSome && (prog.generics.lookup f).isNone && !isMadeInstance f
    let args := if declared || (env.lookup f).isSome then args.map (env.asFunction prog) else args
    let args := match augOps.lookup f, args with
      | some op, [.place p, e] => [.place p, openOperand prog (inferBase prog env p).ty (inPlaceMethod op) e]
      | _, _ => if (env.lookup f).isNone && overloadedFun prog f then openBracesIn args else args
    if let some e := askedMethod? prog env f args <|> reversedBraces? prog env f args <|>
        askedMath? prog env iteratedPlace f args then e else
    -- `range(.MAX)`: several forms of `range` take one argument, and `.MAX` fits each of them.
    if f == "range" && args.length == 1 && args.all startsExpected && builtinName prog f then .call (noMatchName f) [] else
    let args := if f != "range" || !builtinName prog f || (env.lookup f).isSome || (findFun prog "_one_index").isNone then args else
      args.map fun a => indexedBy prog "_one_index" (a, (inferExpr prog env .unknown a).2)
    match bracketsOf "sort" f with
    | some given =>
      if builtinName prog "sort" && (env.lookup "sort").isNone then bindSort prog env given args else .call f args
    | none =>
    if f == "prefetch[params=True]" then bindPrefetch prog env args else
    let g := (f.takeWhile (· != '[')).toString
    if let some written := (if g != f && hasBrackets prog env g then bracketsOf g f else none) then
      bindBrackets prog env g written args else
    match turnCall prog env f with
      | some (f, k) => bindTurn prog env f k args
      | none => match env.lookup f with
        | some (.struct _) => bindCalled prog env (.place (.var f)) args
        | _ => bindNewList prog env f none args (bindCall prog env f)
  | .list t es =>
    let made := match es.map splitKeyword with
      | [(some x, e)] => if x != "copy" && x != "move" then none else
        let t := env.collectionType prog false t
        some ((env.copyOrMove prog (some t) x e).getD (.call (noMatchName (Print.tyText t)) [borrowedTransfer e]))
      | _ => none
    made.getD (.list t es)
  | .listInit t es => bindNewList prog env "List" (some t) es (.listInit t)
  | e => e

mutual
/-- The place `p` with the calls in it bound. -/
def bindPlace (prog : Program) (env : TyEnv) : Place → Place
  | .var x => .var x
  | .field p f =>
    if let some e := env.typeAttribute? prog p f then .deref "$refPart" (bindMade prog env e) else
    let p := instanceBase prog env (memberBase prog env (bindPlace prog env p))
    if answersName prog (inferBase prog env p).ty f then .index p (attributeIndex f) else .field p f
  | .index p (.call f args) =>
    let (p, args) := (memberBase prog env (bindPlace prog env p), bindList prog env args)
    if f == attributeCall || isBoundIndices f then .index p (.call f args) else
    if f == indicesCall then bindIndices prog env p args else
      let i := bindCall prog env f args
      if bindsIndex prog then bindIndices prog env p [i] else .index p i
  | .index p i =>
    let (p, i) := (methodBase prog env (memberBase prog env (bindPlace prog env p)), bindExpr prog env i)
    if bindsIndex prog || staticGetter prog env p then bindIndices prog env p [i] else .index p i
  | .transferred p =>
    let p := bindPlace prog env p
    if (env.wholeValue? prog p).isSome then p else .transferred p
  | .deref x e => .deref x (bindExpr prog env e)

/-- The expression `e` with the calls in it bound, inner ones first. -/
def bindExpr (prog : Program) (env : TyEnv) : Expr → Expr
  | .place p =>
    let p := bindPlace prog env p
    (env.constantFound? prog p).getD (readIndices prog env p)
  | .transfer p =>
    let p := memberBase prog env (bindPlace prog env p)
    (env.wholeValue? prog p).getD (.transfer p)
  | .copy p =>
    if (p matches .var _) && env.holdsIndex (splitPlace p).1 then .place p else
    let p := memberBase prog env (bindPlace prog env p)
    if lacksCopy prog (inferBase prog env p).ty then bindCalled prog env (readIndices prog env (.index p (attributeIndex "copy"))) []
    else if declaresSeveral prog (inferBase prog env p).ty "copy" then bindMethod prog env p "copy" []
    else .copy p
  | .call f args => bindMade prog env (.call f (bindList prog env args))
  | .method p m args =>
    let p := instanceBase prog env (memberBase prog env (bindPlace prog env p))
    let args := env.numberArgs prog p m (bindList prog env args)
    let args := if m == "append" && !(splitPlace p).1.startsWith "$" then args.map (env.asFunction prog) else args
    -- With no method `m`, what its struct answers to the name is called.
    if let some (.index q i) := sliceSubscript? prog env p m args then readIndices prog env (bindIndices prog env q [i]) else
    if let some e := env.typeAttribute? prog p m then bindCalled prog env (bindMade prog env e) args else
    if answersName prog (inferBase prog env p).ty m && !givenByTrait prog (inferBase prog env p).ty m then
      bindCalled prog env (readIndices prog env (.index p (attributeIndex m))) args
    else if let some e := env.namedMember prog p m args then e
    else
      let (p, m) := calledField prog env p m
      bindMethod prog env p m (if declaresSeveral prog (inferBase prog env p).ty m then openBracesIn args else args)
  | .list t@(.listIter ..) es => .list t (typedArguments t (bindList prog env es))
  | .unary op a => .unary op (bindExpr prog env a)
  | .callValue .unknown c args =>
    let args := bindList prog env args
    let turn := match c with
      | .place (.index (.var f) k) => turnFunction prog env f k
      | _ => none
    let brackets := match c with
      | .place (.index (.var f) a) => if hasBrackets prog env f then some (bindBrackets prog env f [(none, a)] args) else none
      | _ => none
    if let some e := brackets then e else
    match turn with
    | some (f, k) => bindTurn prog env f k args
    | none => (bracketedIterator? prog env c args <|> bracketedMethod? prog env c args).getD <|
        bindCalled prog env (bindExpr prog env c) args
  | .binary op a b => bindBinary prog env op (bindExpr prog env a) (bindExpr prog env b)
  | .list t es => bindMade prog env (.list t (bindList prog env es))
  | .listInit t es => bindMade prog env (.listInit t (bindList prog env es))
  | .callValue t c args => .callValue t (bindExpr prog env c) (bindList prog env args)
  | .withDrops e pre early post => .withDrops (bindExpr prog env e) pre early post
  | .temp x e => .temp x (bindExpr prog env e)
  | e => e

/-- The expressions `es` with the calls in them bound. -/
def bindList (prog : Program) (env : TyEnv) : List Expr → List Expr
  | [] => []
  | e :: es => bindExpr prog env e :: bindList prog env es
end

/-- The value `e` that a variable is given, with the calls in it bound. A
transfer of a whole value (`TyEnv.wholeValue?`) moves it into the variable from a
temporary of its own (`movedValue`). A conditional that is a reference to one of
two views gives a copy of the view (#1225). -/
def bindGiven (prog : Program) (env : TyEnv) : Expr → Expr
  | e@(.call "$if" [_, a, b]) =>
    let e := bindExpr prog env e
    if (env.picked prog a b).any (·.2 matches .listIter ..) then .copy (.deref "$ref" e) else e
  | .transfer p =>
    let p := memberBase prog env (bindPlace prog env p)
    ((env.wholeValue? prog p).map fun e => .transfer (.deref movedValue e)).getD (.transfer p)
  | e => bindExpr prog env e

/-- The statement `st` with the calls in its own expressions bound, but not
those in the blocks it holds. A call that is bound stays as it is. -/
def bindCalls (prog : Program) (env : TyEnv) (st : Stmt) : Stmt := match sliceTarget prog env st with
  | .decl x t init => .decl x t (init.map fun e => bindGiven prog env (if t matches .fn .. || calledTy t then env.asFunction prog e else e))
  | .refDecl x e => .refDecl x (bindExpr prog env e)
  | .assign p e => match p with
    | .index q i => match storedIndices? prog env q i, bindsIndex prog with
      | some args, _ =>
        let args := storedSlices prog env q args e
        storeIndices prog env (memberBase prog env (bindPlace prog env q)) (bindList prog env args) (bindExpr prog env e)
      | none, binds =>
        let base := memberBase prog env (bindPlace prog env q)
        if !(binds || slicesApart prog env q || severalSetters prog env base || listMisfit prog env q i || lacksStore prog env q) then
          .assign (bindPlace prog env p) (bindGiven prog env e)
        else
        let args := storedSlices prog env q [i] e
        storeIndices prog env base (bindList prog env args) (bindExpr prog env e)
    | p => .assign (bindPlace prog env p) (bindGiven prog env e)
  | .expr (.call f [.place (.index q i), e]) =>
    if let (some op, some args) := (augOps.lookup f, storedIndices? prog env q i) then
      augmentIndices prog env f op (memberBase prog env (bindPlace prog env q)) (bindList prog env args) (bindExpr prog env e)
    else
    let bound := memberBase prog env (bindPlace prog env (.index q i))
    if bindsIndex prog && (augOps.lookup f).isSome && (manyParts? prog env bound).isSome then
      .expr (.call f [.place bound, bindExpr prog env e])
    else .expr (bindExpr prog env (.call f [.place (.index q i), e]))
  | .expr e@(.method p m [a]) =>
    let update := match env.numberArgs prog p m [a] with
      | [a] => env.numberUpdate prog (bindPlace prog env p) m (bindExpr prog env a)
      | _ => none
    .expr (update.getD (bindExpr prog env e))
  | .expr e =>
    -- `T(copy=x)` alone makes nothing.
    let e := bindExpr prog env e
    if e.copied?.isSome then .discard e.copySource else .expr e
  | .discard e => .discard (bindExpr prog env e)
  | .print args => match bindCall prog env "print" (bindList prog env args) with
    | .call "print" args => .print args
    | e => .expr e
  | .ret value => .ret (value.map (bindExpr prog env))
  | .ifElse c a b => .ifElse (bindExpr prog env c) a b
  | .whileLoop c body => .whileLoop (bindExpr prog env c) body
  | st => st

end MojoGrimoire.Parse
