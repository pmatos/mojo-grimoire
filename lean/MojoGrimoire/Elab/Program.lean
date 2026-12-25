import MojoGrimoire.Elab.Elaborate
import MojoGrimoire.Elab.LastMoves

/-!
Elaborating a program: every function, initializer, method and
destructor of it. A function's body is elaborated by
`MojoGrimoire.Elab.elabFun`, then its last copies into owning
destinations become moves (`MojoGrimoire.Elab.moveBlock`, #1594).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The program `prog` as the function `f` sees it: its `copied` are those of `f`. -/
def seenIn (prog : Program) (f : Name) : Program :=
  { prog with copied := prog.copied.filter (·.1 == baseName f) }

/-- Elaborates a function, method or initializer (`elabFun`), then turns
the copies whose source dies as they are made into moves (`moveBlock`). A method is
one of the struct `owner`. -/
def elabMoved (prog : Program) (fd : FunDecl) (init : Bool := false) (owner : Option Name := none) : FunDecl :=
  let prog := seenIn prog (owner.elim fd.name (methodCallee · fd.name))
  let fd' := elabFun prog fd init
  { fd' with body := moveBlock prog (paramEnv fd.params) fd'.body }

/-- Elaborates the body of the `__deinit__` of the struct `sd`: each field
is a slot of its own, and those whose values are dropped are owned. A part
inside a field that the body assigns is a slot below it (#916). Fields
that die at one operation die in the order it reads them (#799). -/
def elabDeinit (prog : Program) (sd : StructDecl) (body : List Stmt) : List Stmt :=
  let self : Param := ⟨.deinit, "self", .struct sd.name⟩
  let env := paramEnv [self]
  let body := namedTemps prog env (markBlock prog env body)
  let dying := [("self", sd.fields.map (·.1))]
  let parts := keptParts dying (assignedParts prog env [self] body)
  let base := slotsOf dying parts [self]
  let slots := callSlots prog base env base body
  let elaborated := elabBody prog slots env
    ((sd.fields.filter (needsDrop ·.2)).map (.field (.var "self") ·.1)) body (paramParts [.deinit] [self] parts)
  readBlock { dying := ["self"], prog, slots, env } [] elaborated

/-- Elaborates a struct: its initializers, destructor and methods. -/
def elabStruct (prog : Program) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (elabMoved prog (init := true) (owner := some sd.name))
    deinit := sd.deinit.map (elabDeinit prog sd)
    methods := sd.methods.map fun fd => elabMoved prog fd (init := initName fd.name) (owner := some sd.name) }

/-- Elaborates a program. It expects a program that the checker accepts and
that holds no `drop`. -/
def elabProgram (prog : Program) : Program :=
  { prog with structs := prog.structs.map (elabStruct prog), funs := prog.funs.map (elabMoved prog) }

end MojoGrimoire.Elab
