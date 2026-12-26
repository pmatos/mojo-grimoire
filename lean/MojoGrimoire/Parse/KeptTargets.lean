import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.LateFields
import MojoGrimoire.Parse.Unpacking

/-!
What the places of an unpacking assignment keep while its value is evaluated
(#1332, #1599).

In `a[f()], b[i] = e`, the calls in the indices run before `e`, in the order of
the text, and the stores come after it. A place inside an element of a list or
an array is found before `e` too, and kept as a reference. A subscript that a
setter writes keeps the values that its index computes, but not what a place in the
index holds: the setter reads that when it is called.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of what the place that takes the element `k` of `h` keeps while
the right side runs. -/
def keptName (h : Name) (k : Nat) : Name := h ++ "@" ++ toString k

/-- Whether the place `p` lies in an element of a list or an array, or in the
result of a call. -/
def hasIndex (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => hasIndex prog env p
  | .index p _ => hasIndex prog env p || !(env.placeTy prog p).any isTupleTy
  | .deref .. => true

mutual
/-- The place `p`, a part of a subscript read late, in terms of the indices
that are kept of it, in variables whose names start with `kept`, and the
statements that keep them. -/
def keptPart (prog : Program) (env : TyEnv) (kept : Name) : Place → List Stmt × Place
  | .field p f => let (ss, q) := keptPart prog env kept p; (ss, .field q f)
  | .index p i =>
    let (ss, q) := keptPart prog env kept p
    let (is, i) := keptIndex prog env (kept ++ "$" ++ toString ss.length) i
    if lateBase prog env p (getterOf i) then (ss ++ is, .index q i) else
    let x := kept ++ "$" ++ toString (ss.length + is.length)
    (ss ++ is ++ [.refDecl x (.place (.index q i))], .var x)
  | p => ([], p)

/-- The index `i` of a subscript that a setter writes, as `keptPart` gives a
place: the setter reads it when it is called, so a variable is not kept, nor the
name of an attribute, an
element is kept as a reference to it, and so are the indices of a subscript
that is itself read late. -/
def keptIndex (prog : Program) (env : TyEnv) (kept : Name) : Expr → List Stmt × Expr
  | .int n => ([], .int n)
  | .place p =>
    if env.lateRead prog p then let (ss, p) := keptPart prog env kept p; (ss, .place p)
    else if hasIndex prog env p then ([.refDecl kept (.place p)], .place (.var kept))
    else ([], .place p)
  | .call f es =>
    if isBoundIndices f then let (ss, es) := keptIndices prog env kept es; (ss, .call f es)
    else if (attribute? (.call f es)).isSome then ([], .call f es)
    else ([.decl kept .unknown (some (.call f es))], .place (.var kept))
  | i => ([.decl kept .unknown (some i)], .place (.var kept))

/-- Each of the indices `es` as `keptIndex` gives it. -/
def keptIndices (prog : Program) (env : TyEnv) (kept : Name) : List Expr → List Stmt × List Expr
  | [] => ([], [])
  | e :: es =>
    let (ss, e) := keptIndex prog env (kept ++ "$" ++ toString es.length) e
    let (ts, es) := keptIndices prog env kept es
    (ss ++ ts, e :: es)
end

/-- The call that gives the value in which the place `p`, a field, lies. -/
def fieldOfCall? : Place → Option Expr
  | .field p _ => fieldOfCall? p
  | .deref _ e => some (lateValue e)
  | _ => none

/-- Whether the target `p` finds no place: an expression that gives a value of its
own, or a field of one. -/
def TyEnv.findsNone (env : TyEnv) (prog : Program) (p : Place) : Bool :=
  match fieldOfCall? (latePlace p) with
  | none | some (.place _) | some (.transfer _) => false
  | some e => !env.refResult prog (inferExpr prog env .unknown e).1

/-- The place `p`, which takes the element `k` of `h`, in terms of what is
kept of it (`keptName`), and the statements that keep it, before the right
side: the indices of a struct with a setter (`keptIndex`), or a reference to a
place inside an element. A variable, and a field of one, needs nothing, and an
expression that finds no place keeps none (`findsNone`). -/
def keptTarget (prog : Program) (env : TyEnv) (h : Name) (k : Nat) (p : Place) : List Stmt × Place :=
  let kept := keptName h k
  if p matches .deref _ (.call "$late" _) || env.findsNone prog p then ([], p) else
  if env.locatedLast prog p then keptPart prog env kept p else
  match p with
  | .index q i =>
    if (declaredMethod prog (env.placeTy prog q) (setterOf i)).isSome then
      let (ss, i) := keptIndex prog env kept i
      (ss, .index q i)
    else if (env.placeTy prog q).any isTupleTy then ([], p)
    else ([.refDecl kept (.place p)], .var kept)
  | p => if hasIndex prog env p && !(env.lateField prog p && env.ofValue prog p) then
      ([.refDecl kept (.place p)], .var kept) else ([], p)

/-- What a `for` that assigns the value `e` to the place `p` runs in each round, where a
setter stores that place back (`storedTarget`, #1819): only what the indices run is
kept, in variables whose names start with `x`, and the place is found when the value
is assigned to it. -/
def storedLate (prog : Program) (env : TyEnv) (x : Name) (p : Place) (e : Expr) : Option (List Stmt) :=
  if x.startsWith placeName && env.locatedLast prog p then
    let (ss, p) := keptPart prog env x p
    some (ss ++ [.assign p e])
  else none

/-- What the places that the pattern `ms` assigns to keep, in the order of
the text. -/
def keptTargets (prog : Program) (env : TyEnv) (ms : List Stmt) : List Stmt :=
  ms.flatMap fun
    | .assign p e => match unpackPart? e with
      | some (h, k) => (keptTarget prog env h k (memberBase prog env (bindPlace prog env p))).1
      | none => []
    | _ => []

/-- The place `p` that takes the value `e` in terms of what is kept of it
(`keptTarget`), when `e` is an element that a pattern assigns. -/
def foundPlace (prog : Program) (env : TyEnv) (p : Place) (e : Expr) : Place :=
  match unpackPart? e with
  | some (h, k) =>
    let (ss, q) := keptTarget prog env h k p
    let held : Stmt → Bool
      | .decl x .. | .refDecl x _ => (env.lookup x).isSome
      | _ => true
    latePlace (if ss.all held then q else p)
  | none => p

end MojoGrimoire.Parse
