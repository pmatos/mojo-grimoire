import MojoGrimoire.Parse.MathTraits
import MojoGrimoire.Parse.FunctionBrackets
import MojoGrimoire.Parse.Subscripts
import MojoGrimoire.Parse.IteratorNames
import MojoGrimoire.Parse.GenericValues
import MojoGrimoire.Parse.NamedMembers
import MojoGrimoire.Parse.Expr
import MojoGrimoire.Parse.WholeValues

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
  if prog.markers.isEmpty || op == .and || op == .or then .binary op a b else
  match (inferExpr prog env .unknown a).2 with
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

/-- The call of the function `f` that turns bits by the count `k` on the
arguments `args`, whose own calls are bound. -/
def bindTurn (prog : Program) (env : TyEnv) (f : Name) (k : Expr) (args : List Expr) : Expr :=
  match bindCall prog env f args with
  | .call g vs => if g == f then .call (givenCallee ["shift"] f) (vs ++ [k]) else .call g vs
  | e => e

/-- The struct of the program that the type `t` is, whose own methods a loop
over it calls. The library's types have loops of their own. -/
def ownIterable? (prog : Program) (t : Ty) : Option StructDecl := do
  let .struct s := t | none
  let g := (genericOf? s).getD s
  guard ((rangeType? t).isNone && !s.startsWith "$" && !isTupleName s && !isTraitName prog s)
  guard (!(preludeStructs ++ ["Set", "Path", "DictEntry"]).contains g && !isArchetype prog s)
  findStruct prog s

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

/-- The call of the value `c`, whose own calls are bound, as are those of its
arguments `args`: of the method `__call__` when its struct has several, one with
parameters in brackets, a static one, one that returns a reference, or one that may be
left an argument (#2047), and else of
the value (`bindReceiver`, `bindCall`). -/
def bindCalled (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Expr :=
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

/-- The call `f(args)`, whose operands are bound, when it is `reversed` of elements in braces: they
stand for a sequence there, not for a set, and each stays where it is (#1825). -/
def reversedBraces? (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Option Expr := do
  let [.call c es@(_ :: _)] := args | none
  guard (f == "reversed" && c == setCall && (env.lookup f).isNone && libraryNames prog f)
  pure (.call f [.call "List" [.list .unknown es]])

/-- The call `c(args)` when `c` gives an iterator function a parameter in brackets. `reversed[T]` of a
sequence of elements of the type `T`, or of a dictionary with such keys, is `reversed` of it, but a literal in
brackets may be a list or an array. No declaration takes any other argument (#1825). -/
def bracketedIterator? (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Option Expr := do
  let .place (.index (.var f) a) := c | none
  guard ((f == "reversed" || iteratorFunctions.contains f) && builtinName prog f && (env.lookup f).isNone)
  let given := (typeArgTy prog (typeArgText a)).toOption
  let ofGiven (e : Expr) := (inferExpr prog env (given.getD .unknown) e).2 == given
  let holdsGiven (e : Expr) := match (inferExpr prog env .unknown e).2 with
    | some (.list t) | some (.array t _) => some t == given
    | some t => isDictTy t && collectionElem? prog t == given
    | none => false
  let fits := given.isSome && match args with
    | [.list _ es] => es.all ofGiven
    | [e@(.call g es)] => if g == setCall then es.all ofGiven else holdsGiven e
    | [e] => holdsGiven e
    | _ => false
  if f != "reversed" || !fits then return .call (noMatchName f) (args.map borrowedTransfer)
  if args matches [.list ..] then return .call (ambiguousName f) args
  return (reversedBraces? prog env f args).getD (.call f args)

/-- The call `c(args)` when `c` gives a method that has no parameters in brackets some of them, as
in `s.upper[0]()`: no declaration takes them. Of a field, empty brackets ask for an element with no
index. -/
def bracketedMethod? (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Option Expr := do
  let .place q := c | none
  let (p, m, several) ← match q with
    | .index (.field p m) _ => some (p, m, false)
    | .field p m => some (p, genericHead m, true)
    | _ => none
  guard (!several || q != .field p m)
  let t ← (inferBase prog env p).ty
  -- Those of the library's own structs may have parameters, as `a.load[ordering=o]()` has.
  guard (!several || !(match t with | .struct s => isLibraryName s | _ => false))
  match boundMethod? prog t m with
  | some (.ambiguousCall _) => return .method p (noMatchName m) args
  | some _ => return .call (misboundCallee .extra) args
  | none => pure ()
  guard (q == .field p (m ++ "[]") && (fieldOf prog t m).isOk)
  pure (.callValue .unknown (.method (.field p m) "__getitem__" []) args)

/-- The call or the literal `e`, whose operands are bound. -/
def bindMade (prog : Program) (env : TyEnv) : Expr → Expr
  | .call "len" [e] => bindCall prog env "len" [e.given]
  | .call f args =>
    if let some e := askedMethod? prog env f args <|> reversedBraces? prog env f args <|>
        askedMath? prog env iteratedPlace f args then e else
    let args := if f != "range" || !builtinName prog f || (env.lookup f).isSome || (findFun prog "_one_index").isNone then args else
      args.map fun a => indexedBy prog "_one_index" (a, (inferExpr prog env .unknown a).2)
    match bracketsOf "sort" f with
    | some given =>
      if builtinName prog "sort" && (env.lookup "sort").isNone then bindSort prog env given args else .call f args
    | none =>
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
    made.getD (.list t (templateElements es))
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
  | .place p => readIndices prog env (bindPlace prog env p)
  | .transfer p =>
    let p := memberBase prog env (bindPlace prog env p)
    (env.wholeValue? prog p).getD (.transfer p)
  | .copy p =>
    let p := memberBase prog env (bindPlace prog env p)
    if lacksCopy prog (inferBase prog env p).ty then bindCalled prog env (readIndices prog env (.index p (attributeIndex "copy"))) []
    else .copy p
  | .call f args => bindMade prog env (.call f (bindList prog env args))
  | .method p m args =>
    let p := instanceBase prog env (memberBase prog env (bindPlace prog env p))
    let args := env.numberArgs prog p m (bindList prog env args)
    -- With no method `m`, what its struct answers to the name is called.
    if let some (.index q i) := sliceSubscript? prog env p m args then readIndices prog env (bindIndices prog env q [i]) else
    if let some e := env.typeAttribute? prog p m then bindCalled prog env (bindMade prog env e) args else
    if answersName prog (inferBase prog env p).ty m && !givenByTrait prog (inferBase prog env p).ty m then
      bindCalled prog env (readIndices prog env (.index p (attributeIndex m))) args
    else if let some e := env.namedMember prog p m args then e
    else
      let (p, m) := calledField prog env p m
      bindMethod prog env p m args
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
  | .decl x t init => .decl x t (init.map (bindGiven prog env))
  | .refDecl x e => .refDecl x (bindExpr prog env e)
  | .assign p e => match p with
    | .index q i => match indices? i, bindsIndex prog with
      | some args, _ =>
        let args := storedSlices prog env q args e
        storeIndices prog env (memberBase prog env (bindPlace prog env q)) (bindList prog env args) (bindExpr prog env e)
      | none, binds =>
        if !(binds || slicesApart prog env q) then .assign (bindPlace prog env p) (bindGiven prog env e) else
        let args := storedSlices prog env q [i] e
        storeIndices prog env (memberBase prog env (bindPlace prog env q)) (bindList prog env args) (bindExpr prog env e)
    | p => .assign (bindPlace prog env p) (bindGiven prog env e)
  | .expr (.call f [.place (.index q (.call i args)), e]) =>
    match augOps.lookup f with
    | some op => if i == indicesCall then
        augmentIndices prog env f op (memberBase prog env (bindPlace prog env q)) (bindList prog env args) (bindExpr prog env e)
      else .expr (bindExpr prog env (.call f [.place (.index q (.call i args)), e]))
    | none => .expr (bindExpr prog env (.call f [.place (.index q (.call i args)), e]))
  | .expr (.call f [.place (.index q i), e]) =>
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
