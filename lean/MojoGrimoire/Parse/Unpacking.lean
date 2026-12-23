import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Tuple

/-!
How a program writes that a tuple is taken apart (#1332).

`var a, b = e`, `a, b = e` and `for a, b in xs` name the parts of a tuple.
Each is read as a hidden variable that holds the tuple (`unpackName`),
followed by one statement for each part, in the order of the text: `a`
takes the element `0` of the hidden variable, `b` the element `1`. A nested
pattern, as in `var a, (b, c) = e`, takes its element into a hidden variable
of its own, whose parts follow those of the outer one. So each name is
declared by a statement of its own, and every rule of a declaration, of an
assignment and of a `ref` holds for it.

What the hidden variable is, a tuple of its own or a reference to one, and
whether its elements are copied or moved, depends on the types, which
inference finds (`MojoGrimoire.Parse.InferUnpack`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The element `k` of the hidden variable `h`, as a pattern takes it. -/
def unpackPart (h : Name) (k : Nat) : Expr := .place (.index (.var h) (.int k))

/-- The hidden variable and the index in it of the element `e`, if it is
one that a pattern takes. -/
def unpackPart? : Expr → Option (Name × Nat)
  | .place (.index (.var h) (.int (.ofNat k))) => if isUnpacked h then some (h, k) else none
  | _ => none

/-- The part that the statement `s` of a pattern takes. -/
def stmtPart? : Stmt → Option (Name × Nat)
  | .decl _ _ (some e) | .refDecl _ e | .assign _ e | .discard e => unpackPart? e
  | _ => none

/-- How a pattern binds its names: to new variables, to references, or to
places that exist, which it assigns to. -/
inductive PatternKind where
  | var
  | ref
  | assign
  deriving DecidableEq

/-- The statement by which a pattern binds `p` to the element `e`. A
discard of a `var` pattern is the declaration of `_`. -/
def PatternKind.bind (k : PatternKind) (p : Place) (e : Expr) : Stmt :=
  match k, p with
  | .var, .var x => .decl x .unknown (some e)
  | _, .var "_" => .discard e
  | .ref, .var x => .refDecl x e
  | _, p => .assign p e

/-- The callee that a `var` of its own makes of the part of a pattern it
stands before, as in `a, var b = e`, which declares `b` alone. -/
def varPart : Name := "$var"

/-- The callee that a `ref` of its own makes of such a part. -/
def refPart : Name := "$ref"

/-- The statements that take apart the hidden variable `h` into the parts
`ps`, from the index `i`: those of its own elements first, then those of
each nested pattern, which `fuel` bounds. -/
def unpackInto (kind : PatternKind) : Nat → Name → List Expr → List Stmt
  | 0, _, _ => []
  | fuel + 1, h, ps =>
    let parts := ps.zipIdx.map fun (p, i) =>
      let e := unpackPart h i
      match p with
      | .call "$tuple" qs =>
        let inner := h ++ "." ++ toString i
        (Stmt.decl inner .unknown (some e), unpackInto kind fuel inner qs)
      | .call "$var" [.call "$tuple" qs] =>
        let inner := h ++ "." ++ toString i
        (Stmt.decl inner .unknown (some e), unpackInto .var fuel inner qs)
      | .call "$var" [.place q] => (PatternKind.var.bind q e, [])
      | .call "$ref" [.place q] => (PatternKind.ref.bind q e, [])
      | .place q => (kind.bind q e, [])
      | p => (kind.bind (.deref "" p) e, [])
    parts.map (·.1) ++ parts.flatMap (·.2)

/-- How deep patterns nest at most. -/
def unpackDepth : Nat := 64

/-- The statements that the pattern of the parts `ps` stands for, which
takes apart the value `e`, of the type `t` if the program writes it. -/
def unpackStmts (kind : PatternKind) (ps : List Expr) (t : Ty) (e : Expr) : List Stmt :=
  .decl unpackName t (some e) :: unpackInto kind unpackDepth unpackName ps

/-- The hidden variable of a `for` that stores each element into a place
that exists, as in `for s.a in xs`. -/
def targetName : Name := "$target"

/-- The statements at the start of `ss` that take parts of a tuple, those
of one pattern, and the ones after them. -/
def patternSplit (ss : List Stmt) : List Stmt × List Stmt :=
  ss.span fun s => (stmtPart? s).isSome

/-- Whether the pattern of the statements `ms` assigns to places. -/
def assigns (ms : List Stmt) : Bool := ms.any (· matches .assign ..)

/-- The statements among `ms` that take the elements of the hidden variable
`h`, in the order of the text. -/
def partsOf (h : Name) (ms : List Stmt) : List Stmt :=
  ms.filter fun s => (stmtPart? s).any (·.1 == h)

end MojoGrimoire.Parse
