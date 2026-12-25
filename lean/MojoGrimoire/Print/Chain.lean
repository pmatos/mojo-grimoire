import MojoGrimoire.Parse.Assignment
import MojoGrimoire.Print.Simple

/-!
The text of a chain of assignments that no line for each of its targets says
(#1600): one with a computed index, with the value of an element, with a tuple
or with `_` among its targets. It is several statements, the last target's
first, and hidden names join them (`MojoGrimoire.Parse.chainStmts`).
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The place `p` with each hidden index in its place, where `is` gives the
index that each name stands for (`hoistIndices`). -/
def placeIndices (is : List (Name × Expr)) : Place → Place
  | .field p f => .field (placeIndices is p) f
  | .transferred p => .transferred (placeIndices is p)
  | .index p (.place (.var x)) => .index (placeIndices is p) ((is.lookup x).getD (.place (.var x)))
  | .index p i => .index (placeIndices is p) i
  | p => p

/-- The hidden names of indices in the place `p`. -/
def indexNames : Place → List Name
  | .field p _ | .transferred p => indexNames p
  | .index p (.place (.var x)) => indexNames p ++ if x.startsWith "$index" then [x] else []
  | .index p _ => indexNames p
  | _ => []

/-- One target of a chain: its text with the type and the operator after it, the
value it takes, the hidden indices it uses, how many statements it is, and whether
the target before it must follow. -/
structure LinkText where
  text : String
  value : Expr
  indices : List Name := []
  size : Nat := 1
  more : Bool := false

/-- A type after a target, if there is one. -/
def annotationText (t : Ty) : String := if t == .unknown then "" else ": " ++ tyText t

/-- The target of a chain that the statements `ss` start with, with the hidden
indices `is` in their places. -/
def linkText? (is : List (Name × Expr)) : List Stmt → Option LinkText
  | .decl "_" t none :: .assign p v :: _ =>
    some { text := placeText (placeIndices is p) ++ annotationText t ++ " =", value := v, indices := indexNames p, size := 2 }
  | .decl "$typed" t (some v) :: .assign p (.transfer (.var "$typed")) :: _ =>
    if t != .unknown && takesContext v then
      some { text := placeText (placeIndices is p) ++ annotationText t ++ " =", value := v, indices := indexNames p, size := 2 }
    else some { text := "_" ++ annotationText t ++ " =", value := v, more := true }
  | .decl "$typed" t (some v) :: _ => some { text := "_" ++ annotationText t ++ " =", value := v, more := true }
  | .refDecl "$typed" v :: _ => some { text := "ref _ =", value := v, more := true }
  | .decl x t (some v) :: rest =>
    if x == unpackName || x == sequenceName then
      let ms := (patternSplit rest).1
      let (word, kind) := patternWord ms
      some { text := word ++ wholePattern (patternText kind ms false unpackDepth x) ++ annotationText t ++ " =", value := v, size := ms.length + 1 }
    else some { text := (if x == "_" then "_" else "var " ++ x) ++ annotationText t ++ " =", value := v }
  | .refDecl x (.call "$typed" [.list t _, v]) :: _ => some { text := "ref " ++ x ++ ": " ++ tyText t ++ " =", value := v }
  | .refDecl x v :: _ => some { text := "ref " ++ x ++ " =", value := v }
  | .discard v :: _ => some { text := "_ =", value := v }
  | .assign p v :: _ => some { text := placeText (placeIndices is p) ++ " =", value := v, indices := indexNames p }
  | .expr (.call f [.place p, v]) :: _ => (augText f).map fun op =>
    { text := placeText (placeIndices is p) ++ " " ++ op, value := v, indices := indexNames p }
  | _ => none

/-- Whether only a chain gives the value `v` to a target: that of an element just
stored, or of a hidden variable. -/
def chainOnly : Expr → Bool
  | .call "$stored" _ | .transfer (.var "$typed") | .place (.var "$typed") => true
  | _ => false

/-- Whether the statements `ss` start with those that say that a target has no value
(`chainStmts`). -/
def startsNoValue : List Stmt → Bool
  | .decl "$typed" .int none :: _ => true
  | _ => false

/-- The targets of a chain in the statements `ss`, the last of the text first, and
how many statements they are. `wanted` are the hidden indices that no target has used
yet, and `more` says that a target must follow. -/
def chainLinks (is : List (Name × Expr)) : Nat → List Name → Bool → List Stmt → List LinkText × Nat
  | 0, _, _, _ => ([], 0)
  | n + 1, wanted, more, ss =>
    let hidden := if startsNoValue ss then 2 else 0
    match linkText? is (ss.drop hidden) with
    | none => ([], 0)
    | some l =>
      if !more && hidden == 0 && wanted.isEmpty && !chainOnly l.value then ([], 0) else
      let (ls, size) := chainLinks is n (wanted.filter (!l.indices.contains ·)) l.more (ss.drop (hidden + l.size))
      (l :: ls, hidden + l.size + size)

/-- The hidden indices that the statements `ss` start with. -/
def hoisted : List Stmt → List (Name × Expr)
  | .decl x _ (some i) :: ss => if x.startsWith "$index" then (x, i) :: hoisted ss else []
  | _ => []

/-- The text of the chain that the statements `ss` start with, if only a chain says
them, and how many of them it is. -/
def chainText? (ss : List Stmt) : Option (String × Nat) :=
  let is := hoisted ss
  let (ls, size) := chainLinks is (ss.length + 1) (is.map (·.1)) true (ss.drop is.length)
  match ls with
  | [] => none
  | l :: rest =>
    if is.isEmpty && rest.isEmpty then none
    else some (" ".intercalate ((l :: rest).reverse.map (·.text)) ++ " " ++ exprText 0 l.value, is.length + size)

end MojoGrimoire.Print
