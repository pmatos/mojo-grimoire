import MojoGrimoire.Parse.InferStmt
import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Parse.Unpacking
import MojoGrimoire.Parse.Iterators

/-!
What it means to take a tuple apart, from the types (#1332).

`var a, b = e`, `a, b = e` and `for a, b in xs` are read as a hidden
variable that holds the tuple and one statement for each part
(`MojoGrimoire.Parse.Unpacking`). The value `e` decides how the parts are
taken:

- a value, a call's result, `t^` or a literal, is a tuple of its own, and
  each element moves out of it into its variable. An element that `_` takes,
  or a variable that the program never names again, stays in the tuple, and
  dies with it when all the others have moved out;
- a place is held by reference, and each element is copied out of it;
- a literal whose elements are all places is built, its elements are copied
  out, and then it dies.

An assignment reads the indices of its places first, then the right side,
which is expected to have the types of the places, and then stores from left
to right. A place inside an element of a list or an array is a reference to
it, in use while the right side is evaluated. In a `for` over a borrowed
list, and over a transferred one, the names are references to the elements,
which none of them may change; `for var` copies the elements of the first
and moves those of the second.

The names of a `var` pattern take their types from the elements, so a value
with another number of them gives one no type, and one that is no tuple does
not have the type that the pattern expects.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether the place `p` names the variable `x`. -/
def Place.names (x : Name) : Place → Bool
  | .var y => y == x
  | .field p _ | .transferred p => Place.names x p
  | .index p i => Place.names x p || Expr.names x i
  | .deref _ e => Expr.names x e

/-- Whether the expression `e` names the variable `x`, as a callee too. -/
def Expr.names (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => Place.names x p
  | .call f es => f == x || Expr.listNames x es
  | .list _ es | .listInit _ es => Expr.listNames x es
  | .method p _ es => Place.names x p || Expr.listNames x es
  | .callValue _ c es => Expr.names x c || Expr.listNames x es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.names x a
  | .binary _ a b => Expr.names x a || Expr.names x b

/-- Whether one of the expressions `es` names the variable `x`. -/
def Expr.listNames (x : Name) : List Expr → Bool
  | [] => false
  | e :: es => Expr.names x e || Expr.listNames x es
end

mutual
/-- Whether the statement `s` names the variable `x`, declares it again
included. -/
def Stmt.names (x : Name) : Stmt → Bool
  | .decl y _ e => y == x || e.any (Expr.names x)
  | .refDecl y e => y == x || Expr.names x e
  | .assign p e => Place.names x p || Expr.names x e
  | .expr e | .discard e => Expr.names x e
  | .print es => Expr.listNames x es
  | .ifElse c a b => Expr.names x c || Stmt.blockNames x a || Stmt.blockNames x b
  | .whileLoop c body => Expr.names x c || Stmt.blockNames x body
  | .ret e => e.any (Expr.names x)
  | .drop p | .dropIfPresent p => Place.names x p
  | .pass | .loopExit _ => false

/-- Whether a statement of the block `ss` names the variable `x`. -/
def Stmt.blockNames (x : Name) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.names x s || Stmt.blockNames x ss
end

mutual
/-- Whether evaluating the place `p` always reads the variable `x`. -/
def Place.reads (x : Name) : Place → Bool
  | .var y => x == y
  | .field p _ | .transferred p => Place.reads x p
  | .index p i => Place.reads x p || Expr.reads x i
  | .deref _ e => Expr.reads x e

/-- Whether evaluating the expression `e` always reads the variable `x`: not
only in an arm of a conditional, in the right operand of `and` or `or`, or in
a clause of a comprehension after the first. -/
def Expr.reads (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => Place.reads x p
  | .call "$if" [c, _, _] | .call "$when" [c, _] => Expr.reads x c
  | .call f [t, a, e] =>
    if (loopBinding? f).isSome then Expr.reads x a else f == x || Expr.listReads x [t, a, e]
  | .call f es => f == x || Expr.listReads x es
  | .list _ es | .listInit _ es => Expr.listReads x es
  | .method p _ es => Place.reads x p || Expr.listReads x es
  | .callValue _ c es => Expr.reads x c || Expr.listReads x es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.reads x a
  | .binary op a b => Expr.reads x a || op != .and && op != .or && Expr.reads x b

/-- Whether evaluating the expressions `es` always reads the variable `x`. -/
def Expr.listReads (x : Name) : List Expr → Bool
  | [] => false
  | e :: es => Expr.reads x e || Expr.listReads x es
end

/-- Whether the statement `s` reads the variable `x` itself, and not only in a
block that it holds or in the condition of a `while`. -/
def Stmt.reads (x : Name) : Stmt → Bool
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) | .ifElse e .. => Expr.reads x e
  | .assign p e => Place.reads x p || Expr.reads x e
  | .print es => Expr.listReads x es
  | .whileLoop (.call f [e]) _ => (loopBinding? f).isSome && Expr.reads x e
  | _ => false

/-- Whether the value `e` that a pattern takes apart is read as a place: a
place, but a subscript only where it can be written to, or a literal of
such values (`placesOnly`). -/
def readsPlace (prog : Program) (env : TyEnv) : Expr → Bool
  | .place (.var x) => (env.lookup x).isSome
  | .place (.index q i) =>
    match declaredMethod prog (env.placeTy prog q) "__getitem__" with
    | some _ => (declaredMethod prog (env.placeTy prog q) "__setitem__").isSome || getsReference prog env q i
    | none => true
  | .place _ => true
  | _ => false

mutual
/-- Whether each element of the tuple literal `es` is a place, or a literal
of places in its turn. -/
def placesOnly (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => true
  | e :: es => placeOrPlaces prog env e && placesOnly prog env es

/-- Whether `e` is a place or a tuple literal of places. -/
def placeOrPlaces (prog : Program) (env : TyEnv) : Expr → Bool
  | .call "$tuple" es => placesOnly prog env es
  | e => readsPlace prog env e || env.refResult prog (inferExpr prog env .unknown e).1
end

/-- The type of the tuple that the pattern of the statements `ms` assigns,
from the types of its places, if each has one; `fuel` bounds how deep it
nests. -/
def targetTy (prog : Program) (env : TyEnv) (ms : List Stmt) : Nat → Name → Option Ty
  | 0, _ => none
  | fuel + 1, h => do
    let ts ← (partsOf h ms).mapM fun
      | .assign p _ => ((inferPlace prog env p).ty).filter (· != .unknown)
      | .decl x _ _ => targetTy prog env ms fuel x
      | _ => none
    pure (.struct (tupleName (ts.map Print.tyText)))

/-- The name of what the place that takes the element `k` of `h` keeps while
the right side runs. -/
def keptName (h : Name) (k : Nat) : Name := h ++ "@" ++ toString k

/-- The place `p`, which takes the element `k` of `h`, in terms of what is
kept of it (`keptName`), and the statement that keeps it, before the right
side: an index of a struct with a setter, or a reference to a place inside
an element. A variable, and a field of one, needs nothing. -/
def keptTarget (prog : Program) (env : TyEnv) (h : Name) (k : Nat) (p : Place) : Option (Stmt × Place) :=
  let kept := keptName h k
  match p with
  | .index q i =>
    if (declaredMethod prog (env.placeTy prog q) "__setitem__").isSome then
      if i matches .int _ then none
      else some (.decl kept .unknown (some i), .index q (.place (.var kept)))
    else if (env.placeTy prog q).any isTupleTy then none
    else some (.refDecl kept (.place p), .var kept)
  | p => if hasIndex p then some (.refDecl kept (.place p), .var kept) else none
where
  /-- Whether the place lies in an element of a list or an array, or in the
  result of a call. -/
  hasIndex : Place → Bool
    | .var _ => false
    | .field p _ | .transferred p => hasIndex p
    | .index p _ => hasIndex p || !(env.placeTy prog p).any isTupleTy
    | .deref .. => true

/-- What the places that the pattern `ms` assigns to keep, in the order of
the text. -/
def keptTargets (prog : Program) (env : TyEnv) (ms : List Stmt) : List Stmt :=
  ms.filterMap fun
    | .assign p e => do
      let (h, k) ← unpackPart? e
      pure (← keptTarget prog env h k p).1
    | _ => none

/-- Whether the statement `s` of a pattern binds `*b`, which no element is
bound to. -/
def starred : Stmt → Bool
  | .decl x _ _ => x.startsWith "*"
  | _ => false

/-- The statements that fail when a pattern of the parts `ps` takes apart
the value `e` of the type `u`, if it does: a `var` or a `for` gives a name
no type when the number of elements differs, and a value that is no tuple
does not have the type of one. -/
def unpackError (prog : Program) (ps : List Stmt) (e : Expr) (u : Ty) : List Stmt :=
  let whole := unpackName ++ "="
  let misfit := [if e matches .place _ then Stmt.refDecl whole e else .decl whole .unknown (some e),
    .decl (unpackName ++ "!") (if u == .noneType then .int else .noneType) (some (.place (.var whole)))]
  match tupleTypes? prog u with
  | some ts =>
    if ts.length == ps.length && !ps.any starred then []
    else if assigns ps then misfit
    else [.decl (match ps with | .decl x .. :: _ | .refDecl x _ :: _ => x | _ => "_") .unknown none]
  | none => if isTupleTy u then [] else misfit

/-- The value of the element that `e` names, which a pattern takes from the
hidden variable `h`: moved out of a tuple of its own, and read otherwise. -/
def takenPart (env : TyEnv) (h : Name) (k : Nat) : Expr × Bool :=
  let own := ownedUnpack h
  if (env.lookup own).isSome then (.transfer (.index (.var own) (.int k)), true)
  else (unpackPart h k, false)

/-- The hidden variable of the element `k` of the tuple `h`, when its name is
`_` or one that the statements after the pattern do not read themselves
(`Stmt.reads`). -/
def heldPart (h : Name) (k : Nat) : Name := h ++ "." ++ toString k

/-- The statements that a `var` pattern of the parts `ps` starts with when it
takes apart the hidden tuple `h`, a value of its own, before the statements
`rest`: they move the whole tuple, element by element, an element that is
taken apart in turn as one. A name that the statements themselves read gets
its element by this move alone. -/
def takeApart (env : TyEnv) (h : Name) (ps rest : List Stmt) : List Stmt :=
  ps.filterMap fun
    | .decl x t (some e) => (unpackPart? e).map fun (_, k) =>
      let y := if isUnpacked x then ownedUnpack x
        else if x == "_" || (env.lookup x).isNone && !rest.any (Stmt.reads x) then heldPart h k else x
      .decl y t (some (.transfer (.index (.var (ownedUnpack h)) (.int k))))
    | _ => none

/-- What a `var` pattern does for the name `x` of the element `k` of the tuple
`h`, once the whole is moved (`takeApart`) into variables of `env`: an element
whose name no statement reads itself moves once more, and one for `_` dies. -/
def bindPart? (env : TyEnv) (h : Name) (k : Nat) (x : Name) (t : Ty) : Option (List Stmt) :=
  let held := heldPart h k
  if (env.lookup held).isSome then
    some [if x == "_" then .discard (.transfer (.var held)) else .decl x t (some (.transfer (.var held)))]
  else if (env.lookup (if isUnpacked x then ownedUnpack x else x)).isSome then some []
  else none

/-- The statements that hold in the hidden variable `h` the tuple `e`, of
the type `t` if the program writes it, for the statements `rest` after it,
which start with those of the pattern. -/
def holdTuple (prog : Program) (env : TyEnv) (h : Name) (t : Ty) (e : Expr) (rest : List Stmt) : List Stmt :=
  let ms := (patternSplit rest).1
  let inner := (unpackPart? e).map fun (h, k) => takenPart env h k
  let exp := if t != .unknown || !assigns ms then t else (targetTy prog env ms unpackDepth h).getD .unknown
  let kept := if inner.isNone then keptTargets prog env ms else []
  let (e, moved) := inner.getD (e, false)
  let (e', u) := if e matches .place _ then inferTarget prog env .unknown e else inferExpr prog env exp e
  let u := (materialized e' u).getD .unknown
  let wrong := if u == .unknown then []
    else if exp != .unknown && u != exp && assigns ms then [Stmt.decl h exp (some e)]
    else unpackError prog (partsOf h ms) e u
  if !wrong.isEmpty then kept ++ wrong else
    kept ++
    if moved then [.decl (ownedUnpack h) t (some e)]
    else if inner.isSome || (t == .unknown || t == u) && (readsPlace prog env e || env.refResult prog e') then
      [.refDecl h e]
    else if placeOrPlaces prog env e then
      let all := h ++ "="
      [.decl all exp (some e), .refDecl h (.place (.var all))]
    else
      -- The transfer of a tuple is the move of the whole that `takeApart` makes.
      let e := match e with
        | .transfer p => if assigns ms then e else .method (.transferred p) "$takeFirst" []
        | e => e
      [.decl (ownedUnpack h) exp (some e)]

/-- The statements that the statement `s` of a pattern stands for, before
the statements `rest`, if it is one. -/
def unpackStmt (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : Option (List Stmt) :=
  match s with
  | .decl x t (some e) =>
    let bound := do
      let (h, k) ← unpackPart? e
      guard (env.lookup (ownedUnpack h)).isSome
      let (ps, after) := patternSplit rest
      let ps := partsOf h (s :: ps)
      let first := if k == 0 && !assigns ps then takeApart env h ps after else []
      let inner := first.foldl (init := env) fun env s => match s with
        | .decl y .. => env.push y .unknown
        | _ => env
      pure (first ++ (← bindPart? inner h k x t))
    if let some ss := bound then
      let own := ownedUnpack x
      some (match env.lookup own with
        | some u => if isUnpacked x then unpackError prog (partsOf x (patternSplit rest).1) (.place (.var own)) u ++ ss else ss
        | none => ss)
    else
    if isUnpacked x then some (holdTuple prog env x t e rest) else
    (unpackPart? e).map fun (h, k) =>
      let (e, moved) := takenPart env h k
      if !moved then [if x == "_" then .discard e else .decl x t (some e)]
      else if x == "_" || (env.lookup x).isNone && !Stmt.blockNames x rest then []
      else [.decl x t (some e)]
  | .refDecl x e =>
    (unpackPart? e).map fun (h, k) =>
      let (e, moved) := takenPart env h k
      [.refDecl x (match e with
        | .transfer p => if moved then .place p else e
        | e => e)]
  | .discard e =>
    (unpackPart? e).map fun (h, k) =>
      let (e, moved) := takenPart env h k
      if moved then [] else [.discard e]
  | .assign p e =>
    (unpackPart? e).map fun (h, k) =>
      let e := (takenPart env h k).1
      let p := if (env.lookup (keptName h k)).isSome then
        ((keptTarget prog env h k p).map (·.2)).getD p else p
      [.assign p e]
  | _ => none

/-- The variable that holds each element `h` of a `for`, which the loop `owns` or not,
and its binding, where `body` names the element as `b` says (`loopTuple`). -/
def nameElement (h : Name) (owns : Bool) (b : LoopBinding) (body : List Stmt) : Name × LoopBinding :=
  if !isUnpacked h then
    (if !owns || h == "_" || body.any (Stmt.reads h) then h
      else if Stmt.blockNames h body then lateName h else unusedName h, b)
  else if owns && b == .var then (ownedUnpack h, .var) else (h, .plain)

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

/-- The statements that fail when the names of a `for`, whose statements
start its `body`, do not fit the tuple `x` that each round takes apart. -/
def loopMisfit (prog : Program) (env : TyEnv) (x : Name) (body : List Stmt) : List Stmt :=
  let ms := (patternSplit body).1
  match env.lookup x, ms.head?.bind stmtPart? with
  | some t, some (h, _) => if t == .unknown then [] else unpackError prog (partsOf h ms) (.place (.var x)) t
  | _, _ => []

/-- Infers the statements that a statement of a pattern stands for
(`unpackStmt`), each where the ones before it are in scope. -/
def inferUnpack (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    Option (List Stmt × TyEnv) :=
  (unpackStmt prog env s rest).map fun ss =>
    let (rev, env) := ss.foldl (init := ([], env)) fun (ss, env) st =>
      let (st', env) := inferSimpleStmt prog result env st
      (st' :: ss, env)
    (rev.reverse, env)

end MojoGrimoire.Parse
