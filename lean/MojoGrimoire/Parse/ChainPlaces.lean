import MojoGrimoire.Parse.ChainValues

/-!
The places that a chain of assignments finds before its value (#1600, #2047).

In `a = r[g(1)] = q[g(2)] = f(5)`, where the getters of `r` and `q` return
references, each getter runs once: `g(1)` and the getter of `r` first, then `g(2)`
and the getter of `q`, and then `f`. The element that `r[g(1)] = …` stored is what
the same reference refers to.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- How the hidden name starts of the reference that a chain keeps to its target `p`,
whose indices are literals and variables (`hoistIndices`). A number makes it one of its own. -/
def linkName : Place → Name
  | .var x => "$link$" ++ x
  | .field p f => linkName p ++ "." ++ f
  | .index p i => linkName p ++ "[" ++ (match i with
    | .int n => toString n
    | .str s => "\"" ++ s ++ "\""
    | .place (.var x) => x
    | _ => "?") ++ "]"
  | .transferred p | .deref _ (.place p) => linkName p
  | .deref x _ => "$link$" ++ x

/-- The places that a chain stores into after `p`, where the statements `rest` follow the
store into `p`, and whether one of them takes the value stored in `p`. -/
def linkedPlaces (p : Place) : List Stmt → List Place × Bool
  | .assign q (.call f [.place o]) :: rest =>
    if f == storedCall && o == p then (q :: (linkedPlaces q rest).1, true) else ([], false)
  | .decl _ _ (some (.call f [.place o])) :: _ | .discard (.call f [.place o]) :: _ => ([], f == storedCall && o == p)
  | _ => ([], false)

/-- The hidden variables that hold indices in the place `p`, in the order of the text. -/
def hiddenIndices : Place → List Name
  | .field p _ | .transferred p => hiddenIndices p
  | .index p (.place (.var x)) => hiddenIndices p ++ if x.startsWith "$index" then [x] else []
  | .index p _ => hiddenIndices p
  | _ => []

/-- Whether the statement declares a hidden variable that holds an index. -/
def declaresIndex : Stmt → Bool
  | .decl x _ (some _) => x.startsWith "$index"
  | _ => false

/-- The places that the chain in the statements `ss` stores into, in the order of the
text, where a target takes the value stored in another, and none in other statements. -/
def chainPlaces (ss : List Stmt) : List Place :=
  match ss.dropWhile declaresIndex with
  | .assign p e :: rest =>
    let (ps, linked) := linkedPlaces p rest
    if linked && !(e matches .call "$stored" _) then (p :: ps).reverse else []
  | _ => []

/-- The places of a chain that are found right before the statement `s` and right after
it, where the statements `rest` follow. A place is found after the last of its indices
and before the first index of the next place, and with no index to wait for, before the
value. -/
def placesAround (s : Stmt) (rest : List Stmt) : List Place × List Place :=
  let ps := chainPlaces (s :: rest)
  let plain := ps.takeWhile (fun p => (hiddenIndices p).isEmpty)
  match s with
  | .decl x _ (some _) =>
    let after := match ps.dropWhile (fun p => (hiddenIndices p).getLast? != some x) with
      | p :: ps => p :: ps.takeWhile (fun p => (hiddenIndices p).isEmpty)
      | [] => []
    (if (ps.flatMap hiddenIndices).head? == some x then plain else [], after)
  | _ => (if plain.length == ps.length then plain else [], [])

/-- The references to those of the places `ps` that a getter gives. -/
def TyEnv.linkLines (env : TyEnv) (prog : Program) (ps : List Place) : List Stmt :=
  let refs := ps.filter fun p => refSubscript prog env p && !setsSubscript prog env p
  refs.zipIdx.map fun (p, k) => .refDecl (linkName p ++ "#" ++ toString (env.vars.length + k)) (.place p)

/-- The name of the last reference that a chain has kept to its target `p`. -/
def TyEnv.linkTo? (env : TyEnv) (p : Place) : Option Name :=
  let start := linkName p ++ "#"
  (env.vars.find? (·.1.startsWith start)).map (·.1)

/-- The first store `s` of a chain into the reference that the chain kept to its place,
if it kept one. -/
def TyEnv.firstStore? (env : TyEnv) : Stmt → Option Stmt
  | .assign p e => (env.linkTo? p).map fun x => .assign (.var x) e
  | _ => none

/-- The statement `s` of a chain in terms of the references that it kept
(`TyEnv.linkLines`). -/
def TyEnv.linkedLine (env : TyEnv) (s : Stmt) : Stmt :=
  let kept (p : Place) : Place := (env.linkTo? p).elim p .var
  let stored (p : Place) (e : Expr) : Expr := (env.linkTo? p).elim e fun x => .place (.var x)
  match s with
  | .assign q e@(.call "$stored" [.place p]) => .assign (kept q) (stored p e)
  | .decl x t (some e@(.call "$stored" [.place p])) => .decl x t (some (stored p e))
  | .discard e@(.call "$stored" [.place p]) => .discard (stored p e)
  | s => s

end MojoGrimoire.Parse
