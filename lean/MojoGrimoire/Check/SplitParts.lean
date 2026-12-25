import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.PointerTypes

/-!
A part that dies on its own where paths split (#1592).

A part of a value that an assignment replaces later dies on its own, at
its last use. Where paths split, it may die so at the start of one path
while another path assigns whole the field that holds it. When that field
is a field of a variable, and not the variable itself, Mojo cannot destroy
the field whole on the paths that join after it, and rejects the program
as `partiallyDestroyed`: in

```
if b:
    q.p = P(T(5), T(6))
q.p.a = T(7)
```

the old `q.p.a` dies on its own where `b` is false, while the other path
assigns `q.p` whole. When the path that splits replaces the variable
itself, `q = Q(...)`, the program is accepted, and so it is on a single
path, `q.p = P(...)` then `q.p.a = T(7)`, and when both paths assign the
field whole.

The check reads the explicit form of a body, where each such death is a
`drop` at the start of its path (`splitPart`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether `p` is reached from a variable through fields only, one at
least: a field of a variable, at any depth. -/
def fieldPlace : Place → Bool
  | .field (.var _) _ => true
  | .field q _ => fieldPlace q
  | _ => false

/-- Whether `p` lies strictly below the place `f`. -/
def strictlyBelow (f : Place) : Place → Bool
  | .field q _ | .index q _ | .transferred q => q == f || strictlyBelow f q
  | .var _ | .deref .. => false

/-- The variable that a place starts from. -/
def placeRoot : Place → Name
  | .var x | .deref x _ => x
  | .field p _ | .index p _ | .transferred p => placeRoot p

/-- The fields of variables that the statements `b` assign whole, at any
depth (`fieldPlace`). -/
def assignedFields : List Stmt → List Place
  | [] => []
  | s :: b => (match s with
      | .assign p _ => if fieldPlace p then [p] else []
      | .ifElse _ x y => assignedFields x ++ assignedFields y
      | .whileLoop _ x => assignedFields x
      | _ => []) ++ assignedFields b

/-- The parts that the statements `b` destroy, at any depth. -/
def droppedParts : List Stmt → List Place
  | [] => []
  | s :: b => (match s with
      | .drop p | .dropIfPresent p => [p]
      | .ifElse _ x y => droppedParts x ++ droppedParts y
      | .whileLoop _ x => droppedParts x
      | _ => []) ++ droppedParts b

/-- A part that one path destroys on its own while the other assigns whole
a field of a variable that holds it: what `x` destroys below what `y`
assigns and `x` does not. -/
def crossPart (x y : List Stmt) : Option Place :=
  let own := assignedFields x
  (droppedParts x).find? fun p => (assignedFields y).any fun f => strictlyBelow f p && !own.contains f

/-- The first part, in the explicit statements `b`, that dies on its own on
one path of an `if` while the other path assigns whole the field of a
variable that holds it. -/
def splitPart : List Stmt → Option Place
  | [] => none
  | s :: b => ((match s with
      | .ifElse _ x y => (crossPart x y <|> crossPart y x) <|> splitPart x <|> splitPart y
      | .whileLoop _ x => splitPart x
      | _ => none) <|> splitPart b)

/-- The bodies of the program `prog` written in its source, each with where
it is, in the order in which `checkTypes` checks them: the free functions
in the order of their declarations, then each struct's members. -/
def sourceBodies (prog : Program) : List (Name × FunDecl) :=
  let funs := prog.declOrder.flatMap fun
    | .func i => (prog.funs[i]?.map fun fd => (fd.name, fd)).toList
    | .struct _ _ => []
  funs ++ prog.declOrder.flatMap fun
    | .func _ => []
    | .struct i ms => match prog.structs[i]? with
      | some sd => ms.filterMap fun
        | .init => sd.init.map (sd.name ++ ".__init__", ·)
        | .deinit => sd.deinit.map fun body =>
          (sd.name ++ ".__deinit__", ownDeinit prog sd.name body)
        | .method j => sd.methods[j]?.map fun fd => (sd.name ++ "." ++ fd.name, fd)
        | .field _ => none
      | none => []

/-- Rejects explicit bodies where a part dies on its own on one path while
another assigns whole the field that holds it (`splitPart`). -/
def checkSplitParts (ir : Program) : Except Rejection Unit :=
  for (w, fd) in sourceBodies ir do
    if let some p := splitPart fd.body then throw ⟨w, .partiallyDestroyed (placeRoot p)⟩

end MojoGrimoire.Check
