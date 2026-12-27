import MojoGrimoire.Check.Block
import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.MayRaise
import MojoGrimoire.Check.PointerTypes
import MojoGrimoire.Check.Reach
import MojoGrimoire.Check.Traits

/-!
A part that dies on its own where paths split (#1592).

A part of a value that an assignment replaces later dies on its own, at its
last use, and so does the value that holds it when that is replaced whole.
Where paths split, one of them may start with the death of a part, since the
part is what it replaces next, while another starts with the death of the
field that holds it. When that field is a field of a variable, and not the
variable itself, Mojo cannot destroy the field whole on the second path, and
rejects the program as `partiallyDestroyed`: in

```
if b:
    q.p = P(T(5), T(6))
q.p.a = T(7)
```

the old `q.p.a` dies on its own where `b` is false, while the other path
starts with the death of `q.p`. When the path that splits replaces the
variable itself, `q = Q(...)`, the program is accepted, and so it is on a
single path, `q.p = P(...)` then `q.p.a = T(7)`, when both paths assign the
field whole, and when either reads `q.p.a` first, which then dies after that
use and not at the split. A part without a destructor to run, a number or a
`Bool`, ends no value early.

Paths split at an `if`, at the end of a loop, and at each statement that
may raise: one path goes on after it, and the other to the handler or the
cleanup around it.

The check reads the explicit form of a body, where each such death is a
`dropIfPresent` at the start of its path (`startDeaths`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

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

/-- The places that the statements `b` assign, at any depth. -/
def assignedPlaces : List Stmt → List Place
  | [] => []
  | s :: b => (match s with
      | .assign p _ => [p]
      | .ifElse _ x y => assignedPlaces x ++ assignedPlaces y
      | .whileLoop _ x => assignedPlaces x
      | _ => []) ++ assignedPlaces b

/-- The variables that the statements `b` declare, at any depth, with their
types. -/
def declaredTypes : List Stmt → TyEnv
  | [] => []
  | s :: b => (match s with
      | .decl x t _ => [(x, t)]
      | .ifElse _ x y => declaredTypes x ++ declaredTypes y
      | .whileLoop _ x => declaredTypes x
      | _ => []) ++ declaredTypes b

/-- Whether the end of a value of the type `t` runs nothing, as far as this
check goes: a number, a `Bool`, and a struct that declares
`TrivialRegisterPassable`. Another struct whose fields need no destructor
has an end like any other. -/
def endsSilently (prog : Program) : Ty → Bool
  | .num _ | .bool => true
  | .struct s => (findStruct prog s).any (·.conformances.contains trivialTrait)
  | _ => false

/-- What dies at the start of the path `b`, if it is still there. -/
def startDeaths : List Stmt → List Place
  | .dropIfPresent p :: b => p :: startDeaths b
  | .drop _ :: b => startDeaths b
  | _ => []

/-- A part that dies on its own at the start of one of two paths, `xs`, while
a field of a variable that holds it dies at the start of the other, `ys`, or
the other way around. -/
def crossPart (prog : Program) (env : TyEnv) (xs ys : List Place) : Option Place :=
  let own (xs ys : List Place) := xs.find? fun p =>
    !(placeTyOf prog env p).any (endsSilently prog) && ys.any fun f => fieldPlace f && strictlyBelow f p
  own xs ys <|> own ys xs

mutual
/-- The first part that dies on its own where paths split in the explicit
statement `s`, while another path starts with the death of the field that
holds it. The statements `after` follow `s`, and `target` is what dies as an
error enters the handler or the cleanup around it. An assignment that may raise
replaces its place only where it does not. -/
def splitStmt (prog : Program) (env : TyEnv) (target : List Place) (s : Stmt) (after : List Stmt) : Option Place :=
  let cross := crossPart prog env
  match s with
  | .ifElse (.call "$try" []) [.ifElse (.call "$success" []) x z] y
  | .ifElse (.call "$try" []) [.ifElse (.call "$leaving" []) x z] y =>
    splitBlock prog env (startDeaths y) x <|> splitBlock prog env target z <|> splitBlock prog env target y
  | .ifElse (.call "$try" []) x y => splitBlock prog env (startDeaths y) x <|> splitBlock prog env target y
  | .ifElse (.call "$finally" []) x y =>
    splitBlock prog env (startDeaths (wayCopy (some .raised) y)) x <|> splitBlock prog env target y
  | .ifElse c x y =>
    (if guardedHead c || c == casesHead then none else
      let (xs, ys) := (startDeaths x, startDeaths y)
      (if canTake c true && canTake c false then cross xs ys else none) <|>
        (if raisesIn prog env c then cross xs target <|> cross ys target else none)) <|>
    splitBlock prog env target x <|> splitBlock prog env target y
  | .whileLoop c x =>
    let (xs, ys) := (startDeaths x, startDeaths after)
    (if canTake c true && canTake c false then cross xs ys else none) <|>
      (if raisesIn prog env c then cross xs target <|> cross ys target else none) <|>
      splitBlock prog env target x
  | .assign p _ => if stmtRaisesIn prog env s then cross (p :: startDeaths after) target else none
  | s => if stmtRaisesIn prog env s then cross (startDeaths after) target else none

/-- The first such part in the explicit statements `b`. -/
def splitBlock (prog : Program) (env : TyEnv) (target : List Place) (b : List Stmt) : Option Place :=
  match b with
  | [] => none
  | s :: b => splitStmt prog env target s b <|> splitBlock prog env target b
end

/-- Whether the body of the function `fd` assigns both a field of a variable and a part of that field. -/
def assignsWithin (fd : FunDecl) : Bool :=
  let assigned := assignedPlaces fd.body
  assigned.any fun f => fieldPlace f && assigned.any (strictlyBelow f)

/-- The first such part in the explicit body of the function `fd`. Only a body that `assignsWithin` finds
can hold one, so no other is read. -/
def splitPart (prog : Program) (fd : FunDecl) : Option Place :=
  if assignsWithin fd then
    splitBlock prog (fd.params.map (fun p => (p.name, p.ty)) ++ declaredTypes fd.body) [] fd.body
  else none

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

/-- Rejects explicit bodies where a part dies on its own at the start of one
path while the field that holds it dies at the start of another
(`splitPart`). -/
def checkSplitParts (ir : Program) : Except Rejection Unit :=
  for (w, fd) in sourceBodies ir do
    if let some p := splitPart ir fd then throw ⟨w, .partiallyDestroyed (placeRoot p)⟩

end MojoGrimoire.Check
