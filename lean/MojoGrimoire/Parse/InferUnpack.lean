import MojoGrimoire.Parse.InferStmt
import MojoGrimoire.Parse.NestedPatterns
import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Parse.ViewTuples
import MojoGrimoire.Parse.VariableUses

/-!
What it means to take a tuple apart, from the types (#1332).

`var a, b = e`, `a, b = e` and `for a, b in xs` are read as a hidden
variable that holds the tuple and one statement for each part
(`MojoGrimoire.Parse.Unpacking`). The value `e` decides how the parts are
taken:

- a value, a call's result, `t^` or a literal, is a tuple of its own, and
  each element moves out of it into its variable. One that `_` takes, or a name
  never used again, stays in the tuple and dies with it after the others moved;
- a place is held by reference, and each element is copied out of it;
- a literal of places only is built, its elements are copied out, and it dies.

An assignment reads the indices of its places first, then the right side,
which is expected to have the types of the places, and then stores from left
to right. A place inside an element of a list or an array is a reference to
it, in use while the right side is evaluated. In a `for` over a borrowed
list, and over a transferred one, the names are references to the elements
that may not change them; `for var` copies the first and moves the second.

The names of a `var` pattern take their types from the elements, so a value with
another number of them gives one no type, and one that is no tuple does not fit.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the value `e` that a pattern takes apart is read as a place: a
place, but a subscript only where it can be written to, or a literal of
such values (`placesOnly`). -/
def readsPlace (prog : Program) (env : TyEnv) : Expr → Bool
  | .place (.var x) => (env.lookup x).isSome
  | .place (.index q i) =>
    match declaredMethod prog (env.placeTy prog q) (getterOf i) with
    | some _ => (declaredMethod prog (env.placeTy prog q) (setterOf i)).isSome || getsReference prog env q i
    | none => true
  | .place p => !isCondValue p
  | _ => false

/-- Whether a pattern takes the place `p` as a value: an element of a list that
a getter read late gives, or a part of one, and for an assignment
(`assigning`) a subscript whose getter is such a one. A field of what the
getter gives is a place. -/
def TyEnv.gotten (prog : Program) (env : TyEnv) (assigning : Bool) : Place → Bool
  | .index q i => if env.storedBack prog (.index q i) then assigning else
      env.storedBack prog q || env.gotten prog assigning q
  | .field (.index q i) _ => !env.storedBack prog (.index q i) && env.gotten prog assigning (.index q i)
  | .field p _ => env.gotten prog assigning p
  | _ => false

mutual
/-- Whether each element of the tuple literal `es` is a place, or a literal
of places in its turn; `assigning` as in `TyEnv.gotten`. -/
def placesOnly (prog : Program) (env : TyEnv) (assigning : Bool) : List Expr → Bool
  | [] => true
  | e :: es => placeOrPlaces prog env assigning e && placesOnly prog env assigning es

/-- Whether `e` is a place or a tuple literal of places, where what a pattern
takes as a value (`TyEnv.gotten`) is none. -/
def placeOrPlaces (prog : Program) (env : TyEnv) (assigning : Bool) : Expr → Bool
  | .call "$tuple" es => placesOnly prog env assigning es
  | .transfer (.var h) => h.startsWith elementMark
  | .place p => readsPlace prog env (.place p) && !env.gotten prog assigning p
  | e => readsPlace prog env e || env.refResult prog (inferExpr prog env .unknown e).1
end

/-- The type that the place `p`, which a pattern assigns, has: that of what the getter
gives where it is a subscript that a setter writes (#1753). -/
def TyEnv.assignedTy? (prog : Program) (env : TyEnv) (p : Place) : Option Ty :=
  match p with
  | .index q i =>
    if (declaredMethod prog (inferPlace prog env q).ty (setterOf i)).isSome then
      (inferExpr prog env .unknown (.place p)).2
    else (inferPlace prog env (latePlace p)).ty
  | p => (inferPlace prog env (latePlace p)).ty

/-- The type of the tuple that the pattern of the statements `ms` assigns,
from the types of its places, if each has one; `fuel` bounds its
depth. -/
def targetTy (prog : Program) (env : TyEnv) (ms : List Stmt) : Nat → Name → Option Ty
  | 0, _ => none
  | fuel + 1, h => do
    let ts ← (partsOf h ms).mapM fun
      | .assign p _ => (env.assignedTy? prog p).filter (· != .unknown)
      | .decl x _ _ => if isUnpacked x then targetTy prog env ms fuel x else none
      | _ => none
    pure (tupleOf ts)

/-- Whether the statement `s` of a pattern is `*b`, which no element is
bound to. -/
def starred : Stmt → Bool
  | .decl x _ _ => x.startsWith "*"
  | _ => false

/-- The statements that fail when the pattern of the statements `ms` takes the
value `e` of the type `u` apart, in the hidden variable `h`: the first
name that it declares has no type when the number of elements differs, and a value
that is no tuple does not have its type. -/
def unpackError (prog : Program) (h : Name) (ms : List Stmt) (e : Expr) (u : Ty) : List Stmt :=
  let ps := partsOf h ms
  let whole := unpackName ++ "="
  let misfit := [if e matches .place _ && !(e matches .place (.var "None")) then Stmt.refDecl whole e else .decl whole .unknown (some e),
    .decl (unpackName ++ "!") (if u == .noneType then .int else .noneType) (some (.place (.var whole)))]
  match tupleTypes? prog u with
  | some ts =>
    if ts.length == ps.length && !ps.any starred then []
    else match firstDeclared? ms unpackDepth h with
      | some x => [.decl x .unknown none]
      | none => misfit
  | none => if isTupleTy u then [] else misfit

/-- The value of the element that `e` names, which a pattern takes from the
hidden variable `h`: moved out of a tuple of its own, and read otherwise, or
from the variable that stands for it when there is no tuple (`sharedPart`,
`ownPart`), or from a tuple that stays whole (`wholeMark`). -/
def takenPart (env : TyEnv) (h : Name) (k : Nat) : Expr × Bool :=
  let own := ownedUnpack h
  if (env.lookup own).isSome then
    if (env.lookup (wholeMark h)).isSome then (.place (.index (.var own) (.int k)), false)
    else (.transfer (.index (.var own) (.int k)), true)
  else if (env.lookup (sharedPart h k)).isSome then (.place (.var (sharedPart h k)), false)
  else if let some t := env.lookup (ownPart h k) then
    (if isView t then .place (.var (ownPart h k)) else .transfer (.var (ownPart h k)), false)
  else (unpackPart h k, false)

/-- The hidden variable of the element `k` of the tuple `h`, when its name is
`_` or one that the statements after the pattern do not read themselves
(`Stmt.reads`). -/
def heldPart (h : Name) (k : Nat) : Name := h ++ "." ++ toString k

/-- The statement that gives the name `x` of a pattern the value `e`: its
declaration, unless that came before (`TyEnv.partAhead`). -/
def giveName (env : TyEnv) (x : Name) (t : Ty) (e : Expr) : Stmt :=
  if env.partAhead x then .assign (.var x) e else .decl x t (some e)

/-- The statements that a pattern of the parts `ps` starts with when it takes
apart the hidden tuple `h`, a value of its own, before the statements `rest`:
they move the whole tuple, element by element, an element that is taken apart in
turn as one. A name that the statements themselves read gets its element by this
move alone, unless it waits for its turn (`TyEnv.partWaits`), as each part of an
assignment does. No tuple among the elements dies before they all have moved. -/
def takeApart (env : TyEnv) (h : Name) (ps rest : List Stmt) : List Stmt :=
  let moves := ps.filterMap fun s => (stmtPart? s).bind fun (_, k) =>
    let e := Expr.transfer (.index (.var (ownedUnpack h)) (.int k))
    match s with
    | .decl x t _ => some <|
      if isUnpacked x then .decl (ownedUnpack x) t (some e)
      else if isHeldSequence x then .decl x t (some e)
      else if env.partAhead x then
        if env.partWaits x || !rest.any (Stmt.reads x) then .decl (heldPart h k) t (some e) else .assign (.var x) e
      else .decl (if x == "_" || (env.lookup x).isNone && !rest.any (Stmt.reads x) then heldPart h k else x) t (some e)
    | .assign .. | .discard _ => if env.partWaits h then some (.decl (heldPart h k) .unknown (some e)) else none
    | _ => none
  moves ++ ps.dropLast.filterMap fun
    | .decl x .. => if isUnpacked x then some (.discard (.place (.var (ownedUnpack x)))) else none
    | _ => none

/-- What a `var` pattern does for the name `x` of the element `k` of the tuple
`h`, once the whole is moved (`takeApart`) into variables of `env`: an element
whose name no statement reads itself moves once more, and one for `_` dies. -/
def bindPart? (env : TyEnv) (h : Name) (k : Nat) (x : Name) (t : Ty) : Option (List Stmt) :=
  let held := heldPart h k
  if (env.lookup held).isSome then
    some [if x == "_" then .discard (.transfer (.var held)) else giveName env x t (.transfer (.var held))]
  else if (env.lookup (if isUnpacked x then ownedUnpack x else x)).isSome then some []
  else none

/-- The type that the pattern of the statements `ms`, of the hidden variable
`h`, expects of its value, when the program writes `t`. -/
def unpackedTy (prog : Program) (env : TyEnv) (h : Name) (t : Ty) (ms : List Stmt) : Ty :=
  if t != .unknown || !assigns ms then t else (targetTy prog env ms unpackDepth h).getD .unknown

/-- The statements that hold the elements of the tuple literal `e` in variables
of their own (`ownPart`) for a pattern of `n` parts, when one of them is a view of a
text, which no tuple holds here (#1820). A move of one of the others shows
nowhere, and none is a written transfer, which a view may forbid. -/
def ownParts? (prog : Program) (env : TyEnv) (h : Name) (n : Nat) (e : Expr) : Option (List Stmt) := do
  let .call f es := e | none
  guard (f == tupleCall && es.length == n && !es.any (· matches .transfer _))
  let ts ← es.mapM fun e => let r := inferExpr prog env .unknown e; materialized r.1 r.2
  guard (ts.any isTextSpan && ts.all fun t => isTextSpan t || t == codepointTy || t matches .num _ | .bool | .string)
  return es.mapIdx fun k e => .decl (ownPart h k) .unknown (some e)

/-- The statements that are the error of an assignment to the parts `ps` of a tuple
when one of them is a name that is no variable: the parts make a tuple first. The name
of a type that is not generic, or of several functions, fits no element, and any other
that has no value, such as that of a generic type, has the error of reading it. -/
def fixedTargets (prog : Program) (env : TyEnv) (ps : List Stmt) : List Stmt :=
  let named := ps.filterMap fun
    | .assign (.var x) _ => if (env.lookup x).isSome then none else some (nameValue prog env x)
    | _ => none
  let isGeneric (r : Expr × Option Ty) := r.2.any fun t => (openTypeValue? t).isSome
  let fitsNone (r : Expr × Option Ty) := r.2.any isTypeValueTy && !isGeneric r ||
    (if let .funRef f := r.1 then isAmbiguousName f else false)
  if named.any fitsNone then [.expr (.call (noMatchName tupleCall) [])] else
  (named.find? fun r => r.2.isNone || isGeneric r).elim [] fun r =>
    [.decl (unpackName ++ "!") .unknown (some r.1)]

/-- The statements that hold in the hidden variable `h` the tuple `e`, of
the type `t` if the program writes it, for the statements `rest` after it,
which start with those of the pattern; `held` says that the places keep their
indices already. -/
def holdTuple (prog : Program) (env : TyEnv) (h : Name) (t : Ty) (e : Expr) (rest : List Stmt) (held : Bool) :
    List Stmt :=
  let ms := (patternSplit rest).1
  let inner := (unpackPart? e).map fun (h, k) => takenPart env h k
  let exp := unpackedTy prog env h t ms
  let kept := if inner.isNone && !held then keptTargets prog env ms else []
  if let some ss := ownParts? prog env h (partsOf h ms).length e then kept ++ ss else
  let (e, moved) := inner.getD (e, false)
  let (e', u) := if e matches .place _ then inferTarget prog env .unknown e else inferExpr prog env exp e
  let u := (materialized e' u).getD .unknown
  let wrong := if u == .unknown then []
    else if exp != .unknown && u != exp && assigns ms then [Stmt.decl h exp (some e)]
    else
      let fixed := if (tupleTypes? prog u).isSome then fixedTargets prog env (partsOf h ms) else []
      if fixed.isEmpty then unpackError prog h ms e u else fixed
  if !wrong.isEmpty then kept ++ wrong else
    kept ++
    if moved then [.decl (ownedUnpack h) t (some e)]
    else if inner.isSome || (t == .unknown || t == u) && (readsPlace prog env e || env.refResult prog e') then
      [.refDecl h e]
    else if placeOrPlaces prog env (assigns ms) e then
      let all := h ++ "="
      [.decl all exp (some e), .refDecl h (.place (.var all))]
    else
      -- The transfer of a tuple is the move of the whole that `takeApart` makes.
      let e := match e with
        | .transfer p => .method (.transferred p) "$takeFirst" []
        | e => e
      [.decl (ownedUnpack h) exp (some e)]

/-- What comes before the statement `s` of a pattern, before the statements
`rest`, when it is the first that takes a part of its tuple: what the pattern
declares ahead (`TyEnv.planPattern`), and the move of the whole tuple when it is
a value of its own (`takeApart`) and no name stands for a part of it (`wholeMark`). -/
def openTuple (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : List Stmt × TyEnv :=
  match stmtPart? s with
  | some (h, 0) =>
    let owned := (env.lookup (ownedUnpack h)).isSome
    let (ms, after) := patternSplit (s :: rest)
    let ps := partsOf h ms
    let (names, env) := env.planPattern prog ms h owned after
    if owned && ps.any (· matches .refDecl ..) then (names, env.push (wholeMark h) .noneType) else
    (names ++ if owned then takeApart env h ps after else [], env)
  | _ => ([], env)

/-- Whether the statement `s`, before the statements `rest`, starts a pattern
with another number of names than the loop has parts for (`sharedPart`). -/
def misfitsShared (env : TyEnv) (s : Stmt) (rest : List Stmt) : Bool :=
  match stmtPart? s with
  | some (h, 0) =>
    let n := (partsOf h (s :: (patternSplit rest).1)).length
    (env.lookup (sharedPart h 0)).isSome &&
      ((env.lookup (sharedPart h (n - 1))).isNone || (env.lookup (sharedPart h n)).isSome)
  | _ => false

/-- The statements that the statement `s` of a pattern stands for, before
the statements `rest`, if it is one, once its tuple is open (`openTuple`);
`held` as in `holdTuple`. -/
def unpackStmt (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) (held : Bool) : Option (List Stmt) :=
  if misfitsShared env s rest then
    some [.decl (match s with | .decl x .. | .refDecl x _ => x | _ => unpackName ++ "!") .unknown none] else
  match s with
  | .decl x t (some e) =>
    let bound := do
      let (h, k) ← unpackPart? e
      guard ((env.lookup (ownedUnpack h)).isSome && (env.lookup (wholeMark h)).isNone)
      bindPart? env h k x t
    if let some ss := bound then
      let own := ownedUnpack x
      some (match env.lookup own with
        | some u => if isUnpacked x then unpackError prog x (patternSplit rest).1 (.place (.var own)) u ++ ss else ss
        | none => ss)
    else
    if isUnpacked x then some (holdTuple prog env x t e rest held) else
    (unpackPart? e).map fun (h, k) =>
      let (e, moved) := takenPart env h k
      if !moved then [if x == "_" then .discard e else giveName env x t e]
      else if x == "_" || (env.lookup x).isNone && !Stmt.blockNames x rest then []
      else [.decl x t (some e)]
  | .refDecl x e =>
    (unpackPart? e).map fun (h, k) =>
      let (e, moved) := takenPart env h k
      let part := sharedPart h k
      if env.counters.contains part then
        [.decl x .unknown (some (env.countedPart part))]
      -- A name for a view is a view of its own.
      else if !(e matches .place (.var _)) && (inferExpr prog env .unknown e).2.any isView then [.decl x .unknown (some e)]
      else [.refDecl x (match e with
        | .transfer p => if moved then .place p else e
        | e => e)]
  | .discard e =>
    (unpackPart? e).map fun (h, k) =>
      if (env.lookup (heldPart h k)).isSome then [.discard (.transfer (.var (heldPart h k)))] else
      let (e, moved) := takenPart env h k
      if moved then [] else [.discard e]
  | .assign p e =>
    (unpackPart? e).map fun (h, k) =>
      let q := foundPlace prog env p e
      if (env.lookup (heldPart h k)).isSome then [.assign q (.transfer (.var (heldPart h k)))] else
      let (part, moved) := takenPart env h k
      -- What a setter takes dies once it is called, and not with the tuple.
      if moved && setsSubscript prog env p && !(inferExpr prog env .unknown part).2.any (byValueIn prog) then
        let own := keptName h k ++ "^"
        [.decl own .unknown (some part), .assign q (.transfer (.var own))]
      else [.assign q part]
  | _ => none

/-- Whether the pattern of the loop variable `h`, whose statements start `body`, takes the parts of a
tuple that the loop owns out of it, without a `var` before the whole pattern (`takesParts`). -/
def takesElement (h : Name) (body : List Stmt) : Bool :=
  let ps := partsOf h (patternSplit body).1
  !ps.isEmpty && ps.all (· matches .decl ..)

/-- The variable that holds each element `h` of a `for`, which the loop `owns` or not,
and its binding (`loopTuple`). -/
def nameElement (h : Name) (owns : Bool) (b : LoopBinding) (body : List Stmt) : Name × LoopBinding :=
  if isHeldSequence h then (h, if owns && b == .var then .var else .plain)
  else if !isUnpacked h then
    (if !owns || h == "_" || body.any (Stmt.reads h) then h
      else if Stmt.blockNames h body then lateName h else unusedName h, b)
  else if owns && (b == .var || takesElement h body) then (ownedUnpack h, .var) else (h, .plain)

/-- The variable and the binding of a `for` over `source`, of the type `t`,
whose `body` names each element `h`, as `b` says. The parts of an element that
the loop owns move out into the names of `for var`, and any other element that
is taken apart is held as one that may not change. An element that the loop
owns gets a hidden name when the body never uses its own (`unusedName`), and a
mark when only a part of the body does that may not run (`lateName`). -/
def TyEnv.loopTuple (env : TyEnv) (prog : Program) (h : Name) (source : Expr) (t : Ty)
    (b : LoopBinding) (body : List Stmt) : Name × LoopBinding :=
  let owns := match t, source with
    | .list _, .place _ | .array .., .place _ => false
    | .list _, _ | .array .., _ => !env.refResult prog source
    | .listIter .., _ => !borrowedIterator t
    | _, _ => (iteratorElement? prog t).isSome
  nameElement h owns b body

/-- Infers the statements that a statement of a pattern stands for
(`unpackStmt`), each where those before it are in scope; `held` as in `holdTuple`. -/
def inferUnpack (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) (rest : List Stmt) (held : Bool) :
    Option (List Stmt × TyEnv) :=
  let run (env : TyEnv) (ss : List Stmt) : List Stmt × TyEnv :=
    let (rev, env) := ss.foldl (init := ([], env)) fun (ss, env) st =>
      let (st', env) := inferSimpleStmt prog result env st
      let env := match st with
        | .refDecl x (.place (.var y)) => if env.loopViews.contains y then { env with loopViews := x :: env.loopViews } else env
        | _ => env
      (match st, st' with
        -- A name that the loop owns, whose value is passed by value too.
        | .decl _ _ (some e@(.method (.transferred (.var y)) _ [])), .decl x t _ =>
          if env.counters.contains y then (.decl x t (some e)) :: ss else st' :: ss
        | _, _ => st' :: ss, env)
    (rev.reverse, env)
  let (opened, env) := openTuple prog env s rest
  let (first, env) := run env opened
  (unpackStmt prog env s rest held).map fun ss =>
    let (own, env) := run env ss
    let env := match s, ss with
      | .refDecl .., [.decl x _ (some (.place _))] => { env with loopViews := x :: env.loopViews }
      | _, _ => env
    (first ++ own, env)

end MojoGrimoire.Parse
