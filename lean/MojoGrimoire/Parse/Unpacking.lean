import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Dict
import MojoGrimoire.Core.Keywords

/-!
How a program writes that a tuple is taken apart (#1332).

`var a, b = e`, `a, b = e` and `for a, b in xs` name the parts of a tuple.
Each is read as a hidden variable that holds the tuple (`unpackName`),
followed by one statement for each part, in the order of the text: `a`
takes the element `0` of the hidden variable, `b` the element `1`. A nested
pattern, as in `var a, (b, c) = e`, takes its element into a hidden variable
of its own, whose parts follow at once. So each name is
declared by a statement of its own, and every rule of a declaration, of an
assignment and of a `ref` holds for it.

A pattern in brackets, `var [a, *b] = e`, takes the elements of a sequence
apart (#1810). It too is a hidden variable (`sequenceName`), then the test of
its length, and one statement for each part, whose element is named by its
number (`itemPart`) until the type of the sequence is known
(`MojoGrimoire.Parse.InferElements`).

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

/-- The callee of a pattern in brackets, `[a, *b]`, of its parts. -/
def elementsPart : Name := "$elements"

/-- The callee of the part `*b` of a pattern in brackets. -/
def starPart : Name := "$star"

/-- The callee of an expression that a `var` or a `ref` stands before, alone or
as a part of a pattern, and that is found by a call: the call runs once the
value is there. -/
def lateTarget : Name := "$late"

/-- The callee of braces with names before what they hold, `{x=a}`. -/
def namedBraces : Name := "$braces"

/-- `namedBraces` with a number after what they hold, which asks for the type that is
expected of them (`MojoGrimoire.Comptime.withMembers`). -/
def askedBraces : Name := "$askedbraces"

/-- The expression that a target finds, which may be a `lateTarget`. -/
def lateValue : Expr → Expr
  | .call "$late" [e] => e
  | e => e

/-- The place `p` of a target, without the mark of a `lateTarget`. -/
def latePlace : Place → Place
  | .deref x e => match lateValue e with
    | .place p => p
    | e => .deref x e
  | p => p

/-- What a target in braces is read as: the names before what they hold say
nothing, since nothing expects a type of it. -/
def unnamedBraces : Expr → Expr
  | .call "$braces" as => .call setCall (as.map (splitKeyword · |>.2))
  | e => e

/-- The element that the part `i` of a pattern in brackets takes from the
sequence `h`, before its type is known: one of the `n` that have a part of their own, not
counting the elements that `*` takes, before which are `star`, or `-1` when
there is no `*`. -/
def itemPart (h : Name) (i n : Nat) (star : Int) : Expr :=
  .place (.index (.var h) (.call "$item" [.int i, .int n, .int star]))

/-- What `*` takes from the sequence `h`: the elements after the first
`before` and before the last `after`. -/
def restItems (h : Name) (before after : Nat) : Expr :=
  .place (.index (.var h) (.call "$rest" [.int before, .int after]))

/-- The hidden variable that holds the value of a list pattern in a chain for the
targets before it. -/
def chainedName : Name := "$chained"

/-- What the hidden variable of a chain holds. -/
def chainedValue : Expr := .place (.var chainedName)

/-- The test that the sequence `h` has `n` elements, or no fewer when `open`
holds. -/
def lengthTest (h : Name) (n : Nat) (more : Bool) : Stmt :=
  .expr (.call "$length" [.place (.var h), .int n, .bool more])

/-- The statement `s` of a pattern in a `for`: a test of a length there says so, and
whether the `for` is `plain`, without `ref`. -/
def loopTest (plain : Bool) : Stmt → Stmt
  | .expr (.call "$length" args) => .expr (.call "$length" (args ++ [.bool plain]))
  | s => s

/-- The place of the `*` among the parts `ps` of a pattern in brackets. -/
def starIndex (ps : List Expr) : Option Nat := ps.findIdx? (· matches .call "$star" _)

/-- Whether a loop that owns a tuple takes the parts `ps` of its pattern out of it without a `var`
before the whole pattern: each part has a `var` of its own, is a pattern itself or is `_`. One plain
name is enough to leave the tuple whole (#1825). -/
def takesParts (ps : List Expr) : Bool :=
  ps.all fun
    | .call "$var" _ | .call "$tuple" _ | .call "$elements" _ => true
    | p => p == .place (.var "_")

mutual
/-- The statements that take apart the hidden variable `h` into the parts
`ps` of a tuple, depth first in the order of the text. `fuel` bounds how deep
patterns nest. -/
def unpackInto (kind : PatternKind) (fuel : Nat) (h : Name) (ps : List Expr) : List Stmt :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    -- A `_` beside parts that are taken out is taken out too.
    let own := if kind == .ref && takesParts ps then .var else kind
    ps.zipIdx.flatMap fun (p, i) =>
      partInto (if p == .place (.var "_") then own else kind) fuel h i p (unpackPart h i)

/-- The statements that take the elements of the sequence `h` into the parts
`ps`, after the test of its length: each element, and what is nested in it, in
the order of the text. -/
def elementsInto (kind : PatternKind) (fuel : Nat) (h : Name) (ps : List Expr) : List Stmt :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    let star := starIndex ps
    let n := ps.length - (if star.isSome then 1 else 0)
    lengthTest h n star.isSome :: ps.zipIdx.flatMap fun ((p, i) : Expr × Nat) =>
      match p with
      | .call "$star" [q] =>
        let rest := restItems h i (n - i)
        if q == .place (.var "_") then [.discard rest] else partInto kind fuel h i q rest
      | p => partInto kind fuel h i p
          (itemPart h (if star.any (· < i) then i - 1 else i) n (star.elim (-1) Int.ofNat))

/-- The statements by which a pattern that binds as `kind` says gives its part
`p`, the `i`th of the hidden variable `h`, the value `e`. -/
def partInto (kind : PatternKind) (fuel : Nat) (h : Name) (i : Nat) (p e : Expr) : List Stmt :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    match p with
    | .call "$tuple" qs =>
      let inner := nestedName unpackName h i
      .decl inner .unknown (some e) :: unpackInto kind fuel inner qs
    | .call "$elements" qs =>
      let inner := nestedName sequenceName h i
      .decl inner .unknown (some e) :: elementsInto kind fuel inner qs
    | .call "$var" [q] => partInto .var fuel h i q e
    | .call "$ref" [q] => partInto .ref fuel h i q e
    | .place q => [kind.bind q e]
    | p => [kind.bind (.deref "" p) e]
end

/-- How deep patterns nest at most. -/
def unpackDepth : Nat := 128

/-- The statements that the pattern of the parts `ps` stands for, which
takes apart the value `e`, of the type `t` if the program writes it. -/
def unpackStmts (kind : PatternKind) (ps : List Expr) (t : Ty) (e : Expr) : List Stmt :=
  .decl unpackName t (some e) :: unpackInto kind unpackDepth unpackName ps

/-- `unpackStmts` for the pattern `[ps]`. -/
def elementStmts (kind : PatternKind) (ps : List Expr) (t : Ty) (e : Expr) : List Stmt :=
  .decl sequenceName t (some e) :: elementsInto kind unpackDepth sequenceName ps

/-- The hidden variable, for a tuple or a sequence, of which the statement `s`
of a pattern takes a part or tests the length. -/
def patternOwner? : Stmt → Option Name
  | .expr (.call "$length" (.place (.var h) :: _)) => some h
  | .decl _ _ (some e) | .refDecl _ e | .assign _ e | .discard e =>
    match e with
    | .place (.index (.var h) (.call "$item" _)) | .place (.index (.var h) (.call "$rest" _)) => some h
    | e => (unpackPart? e).map (·.1)
  | _ => none

/-- The statements at the start of `ss` that take parts of a tuple or of a
sequence, those of one pattern, and the ones after them. -/
def patternSplit (ss : List Stmt) : List Stmt × List Stmt :=
  ss.span fun s => (patternOwner? s).isSome

/-- Whether the pattern of the statements `ms` assigns to places. -/
def assigns (ms : List Stmt) : Bool := ms.any (· matches .assign ..)

/-- The statements among `ms` that take the elements of the hidden variable
`h`, in the order of the text. -/
def partsOf (h : Name) (ms : List Stmt) : List Stmt :=
  ms.filter fun s => (stmtPart? s).any (·.1 == h)

end MojoGrimoire.Parse
