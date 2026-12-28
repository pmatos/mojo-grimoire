import MojoGrimoire.Elab.Counted
import MojoGrimoire.Elab.Return
import MojoGrimoire.Elab.Strip

/-!
Where the source of a copied part dies among the arguments of an operation.

An operation copies the arguments that its owning parameters take one after
the other, `f(a[0], b[0])`. A variable whose last use is one of those
copies dies right after it, before the next argument is copied. The
variable whose part is borrowed, or read by value, still lives until every
argument is read.

Elaboration has already put the death of every such variable once the
operands are read. `settleArgs` takes those that belong to one copy to that
copy, `dyingAfter e ds`: the part `e`, copied in its turn, and then the
death of `ds`.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- How many times the variable `x` is the root of a place in `p`. -/
def placeMentions (x : Name) : Place → Nat
  | .var y => if x == y then 1 else 0
  | .field p _ | .transferred p => placeMentions x p
  | .index p i => placeMentions x p + exprMentions x i
  | .deref _ e => exprMentions x e

/-- How many times the variable `x` is the root of a place in `e`, the
hidden variable that holds a call's value too. -/
def exprMentions (x : Name) : Expr → Nat
  | .place p | .transfer p | .copy p => placeMentions x p
  | .call _ es | .list _ es | .listInit _ es => exprsMentions x es
  | .method p _ es => placeMentions x p + exprsMentions x es
  | .callValue _ c es => exprMentions x c + exprsMentions x es
  | .temp y a => (if x == y then 1 else 0) + exprMentions x a
  | .unary _ a | .withDrops a _ _ _ => exprMentions x a
  | .binary _ a b => exprMentions x a + exprMentions x b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => 0

/-- How many times the variable `x` is the root of a place in `es`. -/
def exprsMentions (x : Name) : List Expr → Nat
  | [] => 0
  | e :: es => exprMentions x e + exprsMentions x es
end

/-- The variable or field `p` as a program writes it. -/
def pathName : Place → Name
  | .field p f => pathName p ++ "." ++ f
  | p => rootOf p

/-- The `ref` variables that may refer into the variable or field `p` or hold it, as `env` lists
them (`refersFrom`). -/
def refsInto (env : TyEnv) (p : Place) : List Name :=
  let path := "&&" ++ pathName p
  env.filterMap fun (y, t) => match t with
    | .struct r => if y == path || y.startsWith (path ++ ".") || y.startsWith "&&" && path.startsWith (y ++ ".") then some r else none
    | _ => none

/-- What `env` lists for the variable `r` after `ref r = e`: the field that `e` is, or else each
variable that `e` names, may be what it refers into. So may what a `ref` variable in `e`
refers into. -/
def refersFrom (env : TyEnv) (r : Name) (e : Expr) : TyEnv :=
  let field := match e with
    | .place p@(.field ..) => if p.isPath && !env.any (·.1 == "&" ++ rootOf p) then some p else none
    | _ => none
  match field with
  | some p => [("&&" ++ pathName p, .struct r)]
  | none => env.filterMap fun (x, _) =>
    if !x.startsWith "&" && (x :: refsInto env (.var x)).any (exprMentions · e != 0) then some ("&&" ++ x, .struct r) else none

/-- Whether the entry `y` of `env` lists a `ref` variable for `path`, for a part of it or for what
holds it (`refsInto`). -/
def meetsPath (path y : Name) : Bool :=
  y == path || y.startsWith (path ++ ".") || y.startsWith "&&" && path.startsWith (y ++ ".")

/-- The entries of `env` for the `ref` variables that `e` names. -/
def namedRefs (env : TyEnv) (e : Expr) : Counted TyEnv :=
  Counted.filter (fun b => ⟨match b.2 with | .struct q => exprMentions q e != 0 | _ => false, 0⟩) env

/-- What `env` lists for `ref r = e` where `refersFrom` does not give the field `e` alone, with the work of
finding it. The entries for the `ref` variables that `e` names are found first, in one pass over `env`, so
that each variable is tested against those alone and not against all of `env` (#971). -/
def refersToAll (env : TyEnv) (r : Name) (e : Expr) : Counted TyEnv :=
  let named := namedRefs env e
  let into := Counted.filter (fun b =>
    if b.1.startsWith "&" then ⟨false, 0⟩
    else if exprMentions b.1 e != 0 then ⟨true, 0⟩
    else
      let path := "&&" ++ b.1
      Counted.any (fun y => ⟨meetsPath path y.1, 0⟩) named.value) env
  ⟨into.value.map fun b => ("&&" ++ b.1, .struct r), named.work + into.work⟩

/-- `refersFrom`, with the work of finding it (`refersToAll`). -/
def refersFromCounted (env : TyEnv) (r : Name) (e : Expr) : Counted TyEnv :=
  match e with
  | .place (.field q f) =>
    let p := Place.field q f
    let held := Counted.any (fun b => ⟨b.1 == "&" ++ rootOf p, 0⟩) env
    if p.isPath && !held.value then ⟨[("&&" ++ pathName p, .struct r)], held.work⟩
    else
      let all := refersToAll env r e
      ⟨all.value, held.work + all.work⟩
  | e => refersToAll env r e

/-- A `ref` variable that may refer into `x` is named by `e` exactly when an entry for one that `e` names
is for `x`. -/
theorem refsInto_any (env : TyEnv) (x : Name) (e : Expr) :
    (refsInto env (.var x)).any (exprMentions · e != 0) =
      (namedRefs env e).value.any fun y => meetsPath ("&&" ++ x) y.1 := by
  have h : refsInto env (.var x) = env.filterMap fun (y, t) => match t with
      | .struct r => if meetsPath ("&&" ++ x) y then some r else none
      | _ => none := rfl
  rw [h, namedRefs, Counted.filter_value]
  generalize meetsPath ("&&" ++ x) = g
  clear h
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨y, t⟩ := b
    cases t with
    | struct q =>
      simp only [List.filterMap_cons, List.filter_cons]
      rcases Bool.eq_false_or_eq_true (g y) with hg | hg <;>
        rcases Bool.eq_false_or_eq_true (exprMentions q e != 0) with hq | hq <;>
        simp only [hg, hq, List.any_cons, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or, ih]
    | _ => simpa only [List.filterMap_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte] using ih

/-- *Theorem: finding the named references first changes nothing.* -/
theorem refersToAll_value (env : TyEnv) (r : Name) (e : Expr) :
    (refersToAll env r e).value = env.filterMap fun (x, _) =>
      if !x.startsWith "&" && (x :: refsInto env (.var x)).any (exprMentions · e != 0)
      then some ("&&" ++ x, .struct r) else none := by
  have kept (test : Name × Ty → Bool) (f : Name × Ty → Name × Ty) :
      (env.filter test).map f = env.filterMap fun b => if test b then some (f b) else none := by
    induction env with
    | nil => rfl
    | cons b env ih => cases h : test b <;> simp only [List.filter_cons, List.filterMap_cons, h, ← ih] <;> rfl
  simp only [refersToAll, Counted.filter_value, List.any_cons, refsInto_any, kept]
  congr 1
  funext b
  cases b.1.startsWith "&" <;> cases exprMentions b.1 e != 0 <;>
    simp only [Counted.any_value, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.true_or, Bool.false_or]

/-- *Theorem: the counted search is the search.* -/
theorem refersFromCounted_value (env : TyEnv) (r : Name) (e : Expr) :
    (refersFromCounted env r e).value = refersFrom env r e := by
  unfold refersFromCounted refersFrom
  split
  · next q f =>
    simp only [Counted.any_value]
    cases (Place.field q f).isPath <;> cases env.any (·.1 == "&" ++ rootOf (.field q f)) <;>
      simp [refersToAll_value]
  · next h =>
    simp only [refersToAll_value]

/-- Whether the parameter `prm` owns what it is given. -/
def owns (prm : Param) : Bool := prm.conv == .owned || prm.conv == .deinit

/-- Whether the operand `e` is a value made before the operation reads the
places among its operands: a literal, an operator's result, or a call that
returns no reference and is no subscript read late. `env` gives the types of
the variables. -/
def madeBefore (prog : Program) (env : TyEnv) : Expr → Bool
  | .withDrops e .. => madeBefore prog env e
  | .call f _ => !lateGetter prog f && (callSig prog f).toOption.any (·.origin.isNone)
  | .method p m es => (methodSigOn prog env p m es.length).any (·.origin.isNone)
  | .list .. | .binary .. | .unary .. => true
  | _ => false

/-- Whether the variable of the place `p` is known, and no `ref` variable that may refer into `x`. -/
def clearRoot (env : TyEnv) (x : Name) (p : Place) : Bool :=
  (env.lookup (rootOf p)).isSome && !(refsInto env (.var x)).contains (rootOf p)

mutual
/-- Whether the operand `e` holds no part of the variable `x` once the
operands are evaluated: its value is made by then, or it reads variables
other than `x`, or returns a reference into them, none of them a `ref` variable that may refer
into `x` (`refsInto`). -/
def clearOf (prog : Program) (env : TyEnv) (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ | .binary .. | .unary .. => true
  | .place p | .transfer p => placeMentions x p == 0 && clearRoot env x p
  | .call f es => madeBefore prog env (.call f []) || allClearOf prog env x es
  | .method p m es => madeBefore prog env (.method p m es) || placeMentions x p == 0 && clearRoot env x p && allClearOf prog env x es
  | .list _ es => allClearOf prog env x es
  | .withDrops e .. => clearOf prog env x e
  | _ => false

/-- Whether none of the operands `es` holds a part of `x` (`clearOf`). -/
def allClearOf (prog : Program) (env : TyEnv) (x : Name) : List Expr → Bool
  | [] => true
  | e :: es => clearOf prog env x e && allClearOf prog env x es
end

/-- Whether the argument `a` copies a part of the variable `x`, or the whole,
into `prm`, which owns it: `a` is a place of `x` or of a `ref` variable that refers into it, or a call
that returns a reference into it, whatever dies with that call. -/
def copiesPart (prog : Program) (env : TyEnv) (prm : Param) (x : Name) (a : Expr) : Bool :=
  owns prm && match a with
    | .place p => rootOf p == x || (refsInto env (.var x)).contains (rootOf p)
    | .call f _ | .withDrops (.call f _) _ _ _ => (x :: refsInto env (.var x)).any (exprMentions · a != 0) && !lateGetter prog f &&
      (callSig prog f).toOption.any (·.origin.isSome)
    | .method p m es | .withDrops (.method p m es) _ _ _ => (x :: refsInto env (.var x)).any (exprMentions · a != 0) &&
      (methodSigOn prog env p m es.length).any (·.origin.isSome)
    | _ => false

/-- The variables among `deaths` of which none of the operands `es` holds a
part. -/
def foreignDeaths (prog : Program) (env : TyEnv) (es : List Expr) (deaths : List Place) : List Place :=
  deaths.filter fun q => match q with
    | .var x => allClearOf prog env x es
    | _ => false

mutual
/-- The variables that die once the operands of the operand `e`, a literal or
a subscript read late, are read, at any depth, though none of them holds a
part of the variable: an operand before `e` is the last to read it. -/
def earlierDeaths (prog : Program) (env : TyEnv) : Expr → List Place
  | .withDrops (.list _ es) pre _ _ => foreignDeaths prog env es (earlierDeathsOf prog env es ++ pre)
  | .withDrops (.call f es) pre _ _ =>
    if lateGetter prog f then foreignDeaths prog env es (earlierDeathsOf prog env es ++ pre) else []
  | .list _ es => foreignDeaths prog env es (earlierDeathsOf prog env es)
  | _ => []

/-- `earlierDeaths` of each of `es`. -/
def earlierDeathsOf (prog : Program) (env : TyEnv) : List Expr → List Place
  | [] => []
  | e :: es => earlierDeaths prog env e ++ earlierDeathsOf prog env es
end

/-- The arguments `args` of an operation passed to `params`, which destroys
`pre` once they are read: each copy of a part of a variable of `pre` that no
later argument, and none read by value, holds a part of, destroys that
variable itself (`dyingAfter`). `read` says whether an argument before these
is read once the copies are made, and holds a part of a variable. Gives the
arguments and what is left of `pre`. -/
def settleFrom (prog : Program) (env : TyEnv) (read : Name → Bool) (pre : List Place) :
    List Param → List Expr → List Expr × List Place
  | prm :: prms, a :: args =>
    let held := fun x => read x || !(owns prm || clearOf prog env x a)
    let rest := settleFrom prog env held pre prms args
    let ends := pre.filter fun q => match q with
      | .var x => copiesPart prog env prm x a && !read x && allClearOf prog env x args
      | _ => false
    if ends.isEmpty then (a :: rest.1, rest.2)
    else (dyingAfter a ends :: rest.1, rest.2.filter (!ends.contains ·))
  | _, args => (args, pre)

/-- Settling the deaths leaves the arguments that erasing the drops leaves. -/
theorem stripExprs_settleFrom (prog : Program) (env : TyEnv) (read : Name → Bool) (pre : List Place) :
    ∀ (prms : List Param) (args : List Expr),
      stripExprs (settleFrom prog env read pre prms args).1 = stripExprs args
  | [], _ => rfl
  | _ :: _, [] => rfl
  | prm :: prms, a :: args => by
    have ih := stripExprs_settleFrom prog env
      (fun x => read x || !(owns prm || clearOf prog env x a)) pre prms args
    simp only [settleFrom]
    split <;> simp only [dyingAfter, stripExprs, stripExpr, ih]

end MojoGrimoire.Elab
