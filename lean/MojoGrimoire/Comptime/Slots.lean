import MojoGrimoire.Comptime.Scope

/-!
Where the body that a pass works on stands in the program, and how it is replaced
(`MojoGrimoire.Comptime.Scope`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The function or the struct of the program that the body at `slot` belongs
to. -/
def Slot.owner (prog : Program) : Slot → Option Name
  | .func i => prog.funs[i]?.map (·.name)
  | .init s | .deinit s | .method s _ | .replaced s _ => prog.structs[s]?.map (·.name)

/-- The place of the body at `slot`, as the checks name it. -/
def Slot.place (prog : Program) (slot : Slot) : Name :=
  let owner := (slot.owner prog).getD ""
  match slot with
  | .func _ => owner
  | .init _ | .replaced .. => methodCallee owner "__init__"
  | .deinit _ => methodCallee owner "__deinit__"
  | .method s i => methodCallee owner (((prog.structs[s]?).bind (·.methods[i]?)).elim "" (·.name))

/-- The program with the body at `slot` replaced by `body`. -/
def setBody (prog : Program) (slot : Slot) (body : List Stmt) : Program :=
  let put (fd : FunDecl) : FunDecl := { fd with body }
  let struct (s : Nat) (f : StructDecl → StructDecl) : Program :=
    { prog with structs := prog.structs.modify s f }
  match slot with
  | .func i => { prog with funs := prog.funs.modify i put }
  | .init s => struct s fun sd => { sd with init := sd.init.map put }
  | .deinit s => struct s fun sd =>
    { sd with deinit := sd.deinit.map fun _ => body
              replacedInits := sd.replacedInits.map fun fd => if fd.name == "__init__" then fd else put fd }
  | .method s i => struct s fun sd => { sd with methods := sd.methods.modify i put }
  | .replaced s i => struct s fun sd => { sd with replacedInits := sd.replacedInits.modify i put }

end MojoGrimoire.Comptime
