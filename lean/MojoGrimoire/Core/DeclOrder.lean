import MojoGrimoire.Core.Program

/-!
The order in which later passes visit the declarations of a program and the members of its
structs: that of the source, if the program records it.
-/

namespace MojoGrimoire.Core

/-- The order of the members of the struct `sd` when none was recorded:
its fields, then its `__init__`, its `__deinit__` and its other methods. -/
def StructDecl.defaultMembers (sd : StructDecl) : List Member :=
  (List.range sd.fields.length).map .field ++ (sd.init.map fun _ => Member.init).toList ++
    (sd.deinit.map fun _ => Member.deinit).toList ++ (List.range sd.methods.length).map .method

/-- Whether these indices visit exactly the entries of a list of length
`size`, each once. The parser numbers each kind of declaration in source
order, so its indices already equal the range. A hand-built permutation may
also visit them in a different order. -/
def completeIndices (indices : List Nat) (size : Nat) : Bool :=
  let expected := List.range size
  indices == expected || indices.mergeSort == expected

/-- Each valid index order is a permutation of all the indices in bounds. -/
theorem completeIndices_perm {indices : List Nat} {size : Nat}
    (h : completeIndices indices size = true) : indices.Perm (List.range size) := by
  simp only [completeIndices, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with same | sorted
  · rw [same]
  · rw [← sorted]
    exact (List.mergeSort_perm indices _).symm

/-- Whether the order lists every field, method and defined special member of
the struct once. The last explicit initializer occupies its source position;
the earlier initializers in `replacedInits` have no separate member entry. -/
def StructDecl.completeMembers (sd : StructDecl) (ms : List Member) : Bool :=
  completeIndices (ms.filterMap fun | .field i => some i | _ => none) sd.fields.length &&
  completeIndices (ms.filterMap fun | .method i => some i | _ => none) sd.methods.length &&
  ms.count .init == sd.init.isSome.toNat && ms.count .deinit == sd.deinit.isSome.toNat

/-- Whether the recorded order covers each declaration and its members once.
Look up structs by index in an array during the member check. -/
def Program.completeOrder (prog : Program) : Bool :=
  let structs := prog.structs.toArray
  completeIndices (prog.order.filterMap fun | .func i => some i | _ => none) prog.funs.length &&
  completeIndices (prog.order.filterMap fun | .struct i _ => some i | _ => none) structs.size &&
  prog.order.all fun
    | .func _ => true
    | .struct i ms => structs[i]?.any (·.completeMembers ms)

/-- The order used by later passes. A complete recorded order preserves the
source's order. With empty or malformed metadata, use every struct in its
default member order followed by every function (#458). -/
def Program.declOrder (prog : Program) : List Decl :=
  if !prog.order.isEmpty && prog.completeOrder then prog.order else
    ((List.range prog.structs.length).zip prog.structs).map (fun (i, sd) => .struct i sd.defaultMembers) ++
      (List.range prog.funs.length).map .func

end MojoGrimoire.Core
