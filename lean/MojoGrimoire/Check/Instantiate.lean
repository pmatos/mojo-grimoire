import MojoGrimoire.Check.Program
import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Elab.Strip

/-!
The instantiation phase, and the checking of whole programs in the
compiler's three tiers (#96 part 7, ADR-2026-11-21-1941).

The compiler instantiates the functions from `main`, after its pass
manager has checked every body, and reports the first that fails: a
literal of `Int`s of the wrong length, or a constant index out of an
array's or an `Int`'s range, in a body, in the order of the body, and
then each of its calls, the last first, depth first. A negative constant
index of a list fails as a call does, and the destructor of a value is
called where the value is destroyed, the one that the struct declares or
else the one that the compiler synthesizes for its fields, and a list's
or an array's calls its elements': the elaborated body's `drop`
statements show where (`MojoGrimoire.Elab.elabProgram`), which the
model keeps among the body's own statements, with a value that an
expression destroys destroyed after its statement (`withDropStmts`). A body is instantiated once. The
bodies that `main` does not reach are then checked in the order of the
declarations, as the model does not yet accept them as the compiler does
(#96's Q2). The order from `main` is the compiler's at `-O3`, the
default. Where its order at `-O0` differs, the order is left undefined
(#324, #331): the model keeps `-O3`'s in a body and in the arguments of
`range`, where it reports a constant index into an array before a literal
of `Int`s of the wrong length whichever is written first
(`MojoGrimoire.Check.Fit`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- The places that the `withDrops` in the simple statement `s` destroy. -/
def stmtDrops : Stmt → List Place
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) => exprDrops e
  | .assign p e => placeDrops p ++ exprDrops e
  | .print args => exprsDrops args
  | _ => []

/-- The `drop` statements of the places `ps` but the hidden variables of
temporaries and the elements: an element that an operation builds a value
in place replaces is destroyed as that operation runs, and its place is no
`drop` a statement may name (#309). -/
def keptDrops (ps : List Place) : List Stmt :=
  (ps.filter fun p => !isTempName (splitPlace p).1 && !splitPlace.indexed p).map .drop

mutual
/-- The statement `s` of an elaborated body with its `drop` statements
kept and every `withDrops` erased. A value that a `withDrops` destroys
is destroyed by a `drop` statement after the statement, or, in a
condition, at the start of each block it leads to and after a loop. The
drops of the hidden variables of temporaries are left out, as their
declarations are (`stripStmt`). -/
def withDropStmt : Stmt → List Stmt
  | .drop p => keptDrops [p]
  | .dropIfPresent p => if isTempName (splitPlace p).1 then [] else [.dropIfPresent p]
  | .ifElse c a b =>
    let ds := keptDrops (exprDrops c)
    [.ifElse (stripExpr c) (ds ++ withDropStmts a) (ds ++ withDropStmts b)]
  | .whileLoop c body =>
    let ds := keptDrops (exprDrops c)
    [.whileLoop (stripExpr c) (ds ++ withDropStmts body)] ++ ds
  | s => stripStmt s ++ keptDrops (stmtDrops s)

/-- The block `b` of an elaborated body with its `drop` statements kept
and every `withDrops` erased (`withDropStmt`). -/
def withDropStmts : List Stmt → List Stmt
  | [] => []
  | s :: rest => withDropStmt s ++ withDropStmts rest
end

/-- The instantiation view of explicit core. Its visible destruction sites
record the calls of destructors in instantiation order. -/
def instantiationView (e : Program) : Program :=
  let fn (fd : FunDecl) : FunDecl := { fd with body := withDropStmts fd.body }
  { e with
    funs := e.funs.map fn
    structs := e.structs.map fun sd =>
      { sd with init := sd.init.map fn, deinit := sd.deinit.map withDropStmts,
                methods := sd.methods.map fn } }

/-- The instantiation view of a source program after one elaboration. -/
def dropsProgram (prog : Program) : Program := instantiationView (elabProgram prog)

/-- The destructors that the compiler synthesizes, `S.__del__`, for each
struct `S` that declares no `__deinit__`: each destroys the fields, which
calls their destructors (`destructorOf`). -/
def synthesizedDestructors (prog : Program) :
    List (Name × (Stage → Except CheckError BodyResult)) :=
  prog.structs.filterMap fun sd =>
    if sd.deinit.isSome then none
    else some (methodCallee sd.name "__del__", fun _ =>
      pure (none, (sd.fields.filterMap fun (_, t) => (destructorOf prog t).map .call).reverse))

/-- Instantiates the body `w` and, depth first, the bodies it calls, the
last call first, unless `visited` holds it, given `bodies`, each with its
check in the instantiation phase; `fuel` bounds the depth. It gives the
bodies visited, or the first error found, located at its body. -/
def instantiate (bodies : List (Name × (Stage → Except CheckError BodyResult))) :
    Nat → Name → List Name → Except Rejection (List Name)
  | 0, _, visited => pure visited
  | n + 1, w, visited => do
    if visited.contains w then return visited
    let some (_, check) := bodies.find? (·.1 == w) | return visited
    let (_, events) ← (check .ends).mapError (⟨w, ·⟩)
    let mut seen := w :: visited
    for e in events do
      match e with
      | .fail err => throw ⟨w, err⟩
      | .call c => seen ← instantiate bodies n c seen
    pure seen

/-- Instantiates the explicit bodies `ir`, with the synthetic destructors
of their declarations. No lowering takes place during this pass. -/
def checkInstBodies (decls ir : Program) (strict : Bool) : Except Rejection Unit := do
  let bodies := declBodies (instantiationView ir) strict .inst ++ synthesizedDestructors decls
  let fuel := bodies.length + 1
  let mut seen ← instantiate bodies fuel "main" []
  for (w, _) in bodies do
    seen ← instantiate bodies fuel w seen

/-- Checks a source program's instantiation tier on its elaboration. -/
def checkInst (prog : Program) (strict : Bool) : Except Rejection Unit :=
  checkInstBodies prog (elabProgram prog) strict

/-- Runs the type and flow checks on the supplied terms. Only their success
forces the explicit bodies for instantiation. -/
def checkTiers (terms : Program) (bodies : Thunk Program) (strict : Bool) :
    Except Rejection Unit := do
  checkFlow terms strict (← checkTypes terms strict)
  checkInstBodies terms bodies.get strict

/-- Checks a program: it is accepted, or rejected with the first error of
the type phase, or else of the flow phase, or else of the instantiation
phase, which the compiler reports in that order of tiers (`Phase`,
ADR-2026-11-21-1941). -/
def checkProgramAs (prog : Program) (strict : Bool) : Except Rejection Unit :=
  checkTiers prog (Thunk.mk fun _ => elabProgram prog) strict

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
          (sd.name ++ ".__deinit__", deinitDecl sd.name body)
        | .method j => sd.methods[j]?.map fun fd => (sd.name ++ "." ++ fd.name, fd)
        | .field _ => none
      | none => []

/-- Rejects a program that the checker accepts, and that holds a constant
test that makes code dead (`programFolds`, #346), at its first test of an
`Int` or a list, as `typeMismatch`: its bodies are checked again in the
type phase with such a test rejected (`State.folds`), from the structs
that the declarations resolve in their order (`resolved`), found once for
them all (#880). -/
def checkFolded (prog : Program) (resolved : List Name := resolvedInOrder prog) :
    Except Rejection Unit :=
  for (w, fd) in sourceBodies prog do
    let _ ← (checkBody prog false .type .ends fd true (resolved := resolved)).mapError (⟨w, ·⟩)

/-- Checks the given terms, and rejects a program that holds a constant
test that makes code dead at its first test of an `Int` or a list
(`checkFolded`). -/
def checkWithBodies (terms : Program) (bodies : Thunk Program) : Except Rejection Unit := do
  checkTiers terms bodies false
  if programFolds terms then checkFolded terms

/-- Checks a program: the type, flow and instantiation tiers, then the
folding pass of a program whose constant test makes code dead. A temporary
origin argument in a place's index is named and destroyed where the
compiler destroys it (#377). -/
def checkProgram (prog : Program) : Except Rejection Unit :=
  checkWithBodies prog (Thunk.mk fun _ => elabProgram prog)

/-- Checks source terms and returns the same elaboration used by the
instantiation pass. Rejection in the type or flow phase needs no elaboration. -/
def checkedElaboration (prog : Program) : Except Rejection Program :=
  let bodies := Thunk.mk fun _ => elabProgram prog
  (checkWithBodies prog bodies).map fun _ => bodies.get

/-- The checked pipeline has the existing source verdict and supplies its
elaboration on success. -/
theorem checkedElaboration_eq (prog : Program) :
    checkedElaboration prog = (checkProgram prog).map (fun _ => elabProgram prog) := rfl

end MojoGrimoire.Check
