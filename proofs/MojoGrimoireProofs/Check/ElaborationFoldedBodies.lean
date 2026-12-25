import MojoGrimoireProofs.Check.ElaborationFlow

/-!
The recheck of an elaborated program visits the bodies of its free functions
and of its struct members. Each has a source counterpart, including the
destructor, whose receiver fields end independently.
-/

namespace MojoGrimoire.Check.ValidationPreservation
open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

/-- One actual declaration in the two programs, with the correct lowering for
an ordinary function body or a fieldwise destructor body. -/
inductive LoweredBody (p : Program) : FunDecl → FunDecl → Prop where
  | function (i : Nat) (fd : FunDecl) (has : p.funs[i]? = some fd) : LoweredBody p fd (elabFun p fd)
  | init (i : Nat) (sd : StructDecl) (has : p.structs[i]? = some sd) (fd : FunDecl) (mem : sd.init = some fd) :
      LoweredBody p fd (elabFun p fd)
  | method (i : Nat) (sd : StructDecl) (has : p.structs[i]? = some sd) (j : Nat) (fd : FunDecl) (mem : sd.methods[j]? = some fd) :
      LoweredBody p fd (elabFun p fd)
  | deinit (i : Nat) (sd : StructDecl) (has : p.structs[i]? = some sd) (body : List Stmt) (mem : sd.deinit = some body) :
      LoweredBody p (deinitDecl sd.name body) (deinitDecl sd.name (elabDeinit p sd body))

abbrev NamedFun := Name × FunDecl

def namedMember (sd : StructDecl) : Member → Option NamedFun
  | .init => sd.init.map (sd.name ++ ".__init__", ·)
  | .deinit => sd.deinit.map fun body => (sd.name ++ ".__deinit__",deinitDecl sd.name body)
  | .method j => sd.methods[j]?.map fun fd => (sd.name ++ "." ++ fd.name,fd)
  | .field _ => none

end MojoGrimoire.Check.ValidationPreservation
