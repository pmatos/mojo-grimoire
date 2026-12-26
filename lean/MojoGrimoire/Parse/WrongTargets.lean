import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Patterns

/-!
Targets that find no place (#1810).

A target is an expression, whatever stands before it. `var` and `ref` declare the
names that stand alone in it or among the parts of a pattern, and mean nothing
to a place that exists already. One that a call finds is found when the value is
there with such a word before it (`lateTarget`), and before the value without one.

An expression that finds no place, as `1` or `{x=a}`, is read as a value and then
the program is rejected. What stands on the right of the `=` comes before what
is wrong in a target in braces, in a target with `var` or `ref`, and in a tuple,
which is one value as soon as one of its parts is no place.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The target `p` as the value that it is where it finds no place. -/
def targetValue (p : Place) : Expr :=
  match latePlace p with
  | .deref _ e => e
  | p => .place p

/-- The statement that fails since a target finds no place. -/
def placeless : Stmt := .decl "_" (indexErrorType (.immutablePlace (.var "_"))) none

/-- The statements that read the targets `es`, which find no place, as values, and
then fail: an assignment changes a value that nothing holds. -/
def wrongTargets (es : List Expr) : List Stmt :=
  let held := es.flatMap fun e => match e with
    | .call f as => if f == setCall || f == dictCall then as else [e]
    | e => [e]
  held.map .expr ++ [placeless]

/-- The parts of the pattern `ms` for a tuple as the values that they are
where the tuple is one. The names that the pattern declares are none. -/
def readParts (ms : List Stmt) : List Expr :=
  let declares := ms.any fun
    | .decl x .. | .refDecl x _ => !isUnpacked x && !isHeldSequence x
    | _ => false
  (ms.filter fun s => (patternOwner? s).any isUnpacked).filterMap fun
    | .assign p _ => some (targetValue p)
    | .discard _ => if declares then none else some (.place (.var "_"))
    | _ => none

/-- The functions of the prelude declared once that have parameters in brackets, without which their names are no
values. -/
def bracketFunctions : List Name := ["abs", "divmod", "hash", "print", "swap"]

/-- The error of the name `x` among several targets when it is that of a function: one with parameters in
brackets has no value without them, which comes first, and nothing assigns to another. An overloaded
function, and one of the program with none, have theirs elsewhere (#934). -/
def TyEnv.functionTarget? (env : TyEnv) (prog : Program) (x : Name) : Option CheckError :=
  let declared := (findFun prog x).isSome || (findStruct prog x).isSome
  if (env.lookup x).isSome then none
  else if (prog.generics.lookup x).isSome && (findStruct prog x).isNone && !overloadedFun prog x ||
    !declared && preludeFunctions.contains x && bracketFunctions.contains x then
    some (.arityMismatch x 1 0)
  else if !declared && preludeFunctions.contains x then some (.immutablePlace (.var x))
  else none

/-- The value that a name which the pattern of a `for` declares is, where the pattern
is read as a value: one of a type of its own, that has nothing and becomes nothing else. -/
def loopedValue : Expr := .call (typeValueName "ref") []

/-- The place `p` with `loopedValue` for the name that it starts from, when `names` has it. -/
def placeInLoop (names : List Name) : Place → Place
  | .var x => if names.contains x then .deref "$refLooped" loopedValue else .var x
  | .field p f => .field (placeInLoop names p) f
  | .index p i => .index (placeInLoop names p) i
  | .transferred p => .transferred (placeInLoop names p)
  | .deref x e => .deref x e

/-- The value `e` in the pattern of a `for` that declares `names` (`loopedValue`), none of
which is an element of a set or a key. -/
def partValue (names : List Name) (e : Expr) : Expr :=
  Expr.mapIn id (fun
    | .call f args =>
      let looped := (· == .place (.deref "$refLooped" loopedValue))
      let hashed := if f == dictCall then args.length / 2 else if f == setCall then args.length else 0
      if (args.take hashed).any looped then .call (noMatchName f) []
      else if f == dictCall then .call f (args.map fun v => if looped v then .int 0 else v)
      else .call f args
    | .place p => .place (placeInLoop names p)
    | .transfer p => .transfer (placeInLoop names p)
    | .copy p => .copy (placeInLoop names p)
    | .method p m args => .method (placeInLoop names p) m args
    | e => e) e

/-- The name that the statement `s` of a pattern declares, or `_` where it takes a part so. -/
def partName? : Stmt → Option Name
  | .decl x .. | .refDecl x _ => if isUnpacked x || isHeldSequence x then none else some x
  | .discard _ => some "_"
  | _ => none

/-- The names that the pattern of the statements `ms` declares. -/
def declaredNames (ms : List Stmt) : List Name := (ms.filterMap partName?).filter (· != "_")

/-- Whether the target `p` of a `for` that declares `names` is read as a value: it finds no
place, or one of `names` stands in it. -/
def TyEnv.readsPart (env : TyEnv) (prog : Program) (names : List Name) (p : Place) : Bool :=
  inLiteral p || env.findsNone prog p || names.any (Place.names · p)

/-- Whether the tuple `h` in the pattern `ms` of a `for` is one value: a part of it, or of a
tuple in it, is read as one (`readsPart`). -/
def TyEnv.isLoopValue (env : TyEnv) (prog : Program) (ms : List Stmt) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, h => (partsOf h ms).any fun
    | .assign p _ => env.readsPart prog (declaredNames ms) p
    | .decl x .. => isUnpacked x && isLoopValue env prog ms fuel x
    | _ => false

/-- The statements that read the parts of the tuple `h`, of the type `t`, in the pattern `ms` of
a `for`, which are no places, in the order of the text. The names of `ms` that are declared
before a part are values in it. A tuple in it has to fit what it takes apart (`unpackError`). -/
def TyEnv.loopReads (env : TyEnv) (prog : Program) (ms : List Stmt) : Nat → Name → Ty → List Stmt
  | 0, _, _ => []
  | fuel + 1, h, t =>
    let ts := (tupleTypes? prog t).getD []
    (partsOf h ms).zipIdx.flatMap fun (s, k) =>
      match s with
      | .assign p v =>
        let names := declaredNames (ms.takeWhile fun | .assign _ w => w != v | _ => true)
        if env.readsPart prog names p then [.expr (partValue names (targetValue p))] else []
      | .decl x .. =>
        let u := ts.getD k .unknown
        if !isUnpacked x || u == .unknown then [] else
        let nameless := (firstDeclared? ms unpackDepth x).isNone && env.isLoopValue prog ms fuel x
        (if nameless && (tupleTypes? prog u).isSome then [] else unpackError prog x ms (.int 0) u) ++
          loopReads env prog ms fuel x u
      | _ => []

/-- The statements that make the tuple `h` in the pattern `ms` of a `for` one value, once its
parts are read, and fail: `_` has no value, no tuple is made of names that `ms` declares, and what
is stored finds no place. -/
def TyEnv.loopValue (env : TyEnv) (prog : Program) (ms : List Stmt) : Nat → Name → List Stmt
  | 0, _ => []
  | fuel + 1, h =>
    let parts := (partsOf h ms).flatMap fun s =>
      if partName? s == some "_" then [Stmt.expr (.place (.var "_"))] else
      match s with
      | .decl x .. => if isUnpacked x then loopValue env prog ms fuel x else []
      | _ => []
    if env.isLoopValue prog ms unpackDepth h then parts ++ [Parse.placeless]
    else if (partsOf h ms).any fun s => (partName? s).any (· != "_") then [.expr (.call (noMatchName tupleCall) [])]
    else parts

/-- The part of the targets `ps` of a tuple that a call finds before the value is there, as it
finds a target of its own, where it finds no place. -/
def TyEnv.wrongCall? (env : TyEnv) (prog : Program) (ps : List Stmt) : Option Expr :=
  ps.findSome? fun
    | s@(.assign p@(.deref _ e) _) =>
      let calls : Bool := match e with
        | .call f _ => !f.startsWith "$"
        | .method .. => true
        | _ => false
      if (patternOwner? s).any isUnpacked && calls && env.findsNone prog p then some e else none
    | _ => none

/-- Whether the parts `ps` of a tuple that is changed in place are not all places. -/
def TyEnv.holdsValue (env : TyEnv) (prog : Program) : List Expr → Bool
  | [] => false
  | e :: es => (match e with
    | .place p => env.findsNone prog p
    | .call f ps => f != tupleCall || holdsValue env prog ps
    | _ => true) || holdsValue env prog es

/-- The statements that fail when the names of a `for`, whose statements
start its `body`, do not fit the tuple `x` that each round takes apart. Where the pattern declares
no name and a part of it finds no place, that is what is wrong. -/
def loopMisfit (prog : Program) (env : TyEnv) (x : Name) (body : List Stmt) : List Stmt :=
  let ms := (patternSplit body).1
  match env.lookup x, ms.head?.bind stmtPart? with
  | some t, some (h, _) =>
    if t == .unknown || (tupleTypes? prog t).isSome && (firstDeclared? ms unpackDepth h).isNone && env.isLoopValue prog ms unpackDepth h
    then [] else unpackError prog h ms (.place (.var x)) t
  | _, _ => []

/-- What the statement `s`, before the statements `rest`, stands for where it
stores into a target that finds no place (`findsNone`), or into one that is
found after the value (`lateTarget`). -/
def TyEnv.wrongTarget? (env : TyEnv) (prog : Program) (s : Stmt) (rest : List Stmt) : Option (List Stmt) :=
  let ms := (patternSplit (s :: rest)).1
  let looped := do
    let (h, 0) ← stmtPart? s | none
    guard (h == unpackName || !(h.drop unpackName.length).toString.contains '.')
    guard (env.isLoopValue prog ms unpackDepth h)
    pure (env.loopReads prog ms unpackDepth h ((env.lookup h).getD .unknown) ++ env.loopValue prog ms unpackDepth h)
  if let some ss := looped then some ss else
  match s with
  | .expr (.call "$late" [e]) => some (if env.findsNone prog (.deref "" e) then wrongTargets [e] else [.expr e])
  | .expr (.call "$length" [.place (.var h), _, _, _]) =>
    -- In a `for`, a part that finds no place comes before what the length may raise.
    rest.findSome? fun
      | s@(.assign p _) => if patternOwner? s == some h && env.findsNone prog p then some (wrongTargets [targetValue p]) else none
      | _ => none
  | .assign p v =>
    if (patternOwner? s).isSome then
      if env.findsNone prog p then some (wrongTargets [targetValue p]) else none
    else match p with
      | .deref _ (.call "$late" _) =>
        if env.findsNone prog p then some (.discard v :: wrongTargets [targetValue p]) else
        let p := latePlace p
        some [.decl lateTarget ((inferPlace prog env p).ty.getD .unknown) (some v), .assign p (.transfer (.var lateTarget))]
      | .deref _ e@(.call f _) => if f == setCall || f == dictCall then some (.discard v :: wrongTargets [e]) else none
      | _ => none
  | .refDecl x (.place p) =>
    if x.startsWith placeName && env.findsNone prog p then some (wrongTargets [targetValue p]) else none
  | .decl h _ (some v) => do
    guard (isUnpacked h && (patternOwner? s).isNone)
    let ms := (patternSplit rest).1
    if let some e := env.wrongCall? prog ms then return wrongTargets [e]
    let functions := ms.filterMap fun
      | .assign (.var x) _ => env.functionTarget? prog x
      | _ => none
    -- An overloaded function of the prelude has no value that converts, which comes before the others.
    let overloaded := ms.any fun
      | .assign (.var x) _ => (env.lookup x).isNone && preludeOverloaded.contains x && builtinName prog x
      | _ => false
    if let some e := if overloaded then none else functions.find? (· matches .arityMismatch ..) <|> functions.head? then
      return [.discard v, .decl "_" (indexErrorType e) none]
    guard (ms.any fun
      | s@(.assign p _) => (patternOwner? s).any isUnpacked && env.findsNone prog p
      | _ => false)
    let u := (inferExpr prog env .unknown v).2.getD .unknown
    match tupleTypes? prog u with
    | some ts =>
      let named := ms.any fun | .decl x .. => !isUnpacked x && !isHeldSequence x | _ => false
      if named && ts.length != (partsOf h ms).length then some [.discard v, .decl (h ++ "!") .unknown none]
      else some (.discard v :: wrongTargets (readParts ms))
    | none =>
      some (if u == .unknown || isTupleTy u then .discard v :: wrongTargets (readParts ms)
        else [.discard v, .decl "_" .noneType (some (.int 0))])
  | .expr (.call f [.place (.deref _ (.call "$tuple" ps)), v]) => do
    let (_, op) ← augOps.find? (·.1 == f)
    let e := Expr.call tupleCall ps
    some (if env.holdsValue prog ps then wrongTargets [e] else [.expr (.binary op e v)])
  | _ => none

end MojoGrimoire.Parse
