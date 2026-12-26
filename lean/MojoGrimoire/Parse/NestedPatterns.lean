import MojoGrimoire.Parse.KeptTargets
import MojoGrimoire.Parse.VariableUses

/-!
Where the parts of a pattern with patterns in it stand until they are bound
(#1810).

`var ((a, b), [c], d) = e` takes the elements in the order of the text. The
names of its tuples are declared first, in that order, and then those of the
sequences in them, so a name of a tuple that comes after a sequence is declared
before it gets its value. Values die in the reverse order.

When `e` is a tuple of its own, the whole of it moves out first, element by
element, and so does each tuple in it when its turn comes. An element moves
straight to its name, but after a sequence, after a name of a `for` that has no `var`, and in an
assignment, it moves to a hidden variable, and from there to its name or place in its turn. A tuple
in the pattern of a `for` with such a name among its own parts stays whole: the name stands for the
part of it, and a `var` beside it copies its own (#1825).

A name that the statements after the pattern read only in a branch or a loop gets its element after the names
that they read themselves. The names of such a pattern are declared first too, so that they
still die in the reverse order of the text (#1593).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name in scope that says that the part `x` of a pattern is declared
already, and waits in a hidden variable for its turn when `held` holds. -/
def plannedMark (held : Bool) (x : Name) : Name := (if held then "$waits " else "$ahead ") ++ x

/-- Whether the part `x` of a pattern waits in a hidden variable for its turn. -/
def TyEnv.partWaits (env : TyEnv) (x : Name) : Bool := (env.lookup (plannedMark true x)).isSome

/-- Whether the name `x` of a pattern is declared before it gets its value. -/
def TyEnv.partAhead (env : TyEnv) (x : Name) : Bool := env.partWaits x || (env.lookup (plannedMark false x)).isSome

/-- The name in scope that says that the tuple `h`, a value of its own, stays whole: a name of its
pattern stands for a part of it. -/
def wholeMark (h : Name) : Name := "$whole " ++ h

/-- A name, or the hidden variable of a pattern, in a pattern for a tuple: its
type where it is a name, and whether a sequence comes before it. -/
structure PlannedPart where
  name : Name
  ty : Option Ty
  after : Bool

/-- The hidden variable of the pattern that takes apart the part of the
statement `s`, if one does. -/
def innerPattern? : Stmt → Option Name
  | .decl x .. | .refDecl x _ => if isUnpacked x || isHeldSequence x then some x else none
  | _ => none

/-- The first name that the pattern of the statements `ms` declares for a part of the
tuple `h`, `_` where it takes one so. `fuel` bounds how deep it nests. -/
def firstDeclared? (ms : List Stmt) : Nat → Name → Option Name
  | 0, _ => none
  | fuel + 1, h => (partsOf h ms).findSome? fun
    | .decl x .. => if isUnpacked x then firstDeclared? ms fuel x else some x
    | .refDecl x _ => some x
    | .discard _ => if assigns ms then none else some "_"
    | _ => none

/-- The names and the patterns in the pattern of the statements `ms` that takes
the tuple `h` of the type `t` apart, without what is in its sequences, and
whether a sequence, or in a tuple that is `owned` a name that stands for its part, is among them or
came before, as `after` says. `fuel` bounds how deep it nests. -/
def plannedParts (prog : Program) (ms : List Stmt) (owned : Bool) : Nat → Bool → Name → Ty → Option (List PlannedPart × Bool)
  | 0, _, _, _ => none
  | fuel + 1, after, h, t => do
    let ts ← tupleTypes? prog t
    let ps := partsOf h ms
    guard (ts.length == ps.length)
    (ps.zip ts).foldlM (init := ([], after)) fun (found, after) (s, t) =>
      match innerPattern? s, s with
      | some x, _ =>
        if isHeldSequence x then pure (found ++ [⟨x, none, after⟩], true) else do
        let (inner, after') ← plannedParts prog ms owned fuel after x t
        pure (found ++ ⟨x, none, after⟩ :: inner, after')
      | none, .decl x _ _ => pure (if x == "_" then found else found ++ [⟨x, some t, after⟩], after)
      | _, .refDecl .. => pure (found, after || owned)
      | _, _ => pure (found, after)

/-- Whether one of the names that the parts `ps` declare gets its element before one that the text
puts ahead of it: the statements `rest` after the pattern read the one themselves (`Stmt.reads`), and the
other only in a branch or a loop. -/
def crossesNames (rest : List Stmt) : List Stmt → Bool
  | .decl x _ _ :: ps =>
    (x != "_" && !rest.any (Stmt.reads x) && Stmt.blockNames x rest &&
      ps.any fun | .decl y _ _ => rest.any (Stmt.reads y) | _ => false) || crossesNames rest ps
  | _ :: ps => crossesNames rest ps
  | [] => false

/-- What comes before the first part of the pattern of the statements `ms` for
the tuple `h`, before the statements `rest`, when it is in none, and has patterns in it or is a value of its
own that places take or whose names cross (`crossesNames`): the declarations of its names, and the names in scope that say how each gets its value
(`plannedMark`). `owned` says whether the tuple is a value of its own. When it is
held by reference, only a name after a sequence needs it. -/
def TyEnv.planPattern (env : TyEnv) (prog : Program) (ms : List Stmt) (h : Name) (owned : Bool)
    (rest : List Stmt) :
    List Stmt × TyEnv :=
  let nested := (partsOf h ms).any (innerPattern? · |>.isSome)
  if !(nested || owned && (assigns ms || crossesNames rest (partsOf h ms))) || env.partAhead h then ([], env) else
  match (env.lookup (if owned then ownedUnpack h else h)).bind (plannedParts prog ms owned unpackDepth false h) with
  | none => ([], env)
  | some (parts, _) =>
    let stores := owned && assigns ms
    let parts := if owned || parts.any (fun p => p.after && p.ty.isSome) then parts else []
    let names := if stores then [] else parts.filterMap fun p => p.ty.map (.decl p.name · none)
    let marked := (h, stores) :: (parts.filter fun p => p.ty.isNone || !stores).map fun p => (p.name, stores || p.after)
    (names, marked.foldl (init := env) fun env (x, held) => env.push (plannedMark held x) .noneType)

end MojoGrimoire.Parse
