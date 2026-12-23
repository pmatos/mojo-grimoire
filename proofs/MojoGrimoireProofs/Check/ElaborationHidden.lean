import MojoGrimoireProofs.Check.ElaborationTypeAlias
import MojoGrimoireProofs.Check.ElaborationTempPrefix
import MojoGrimoireProofs.Check.ElaborationTempEnd

/-!
The hidden cells of the explicit form in the type pass. Elaboration
declares a hidden variable (`isTempName`) for each temporary origin before
its statement, fills it where the temporary is made and destroys it once
its last reference is used. A source state and an explicit state are
related (`Erased`) when they agree on every field but the variables, and
the variables agree on their names, declared types and access modes,
position by position, once the hidden cells are left out. Records of
initialization may differ. The relation gives every source binding its
declaration in the explicit state, and every visible source name the same
declaration back. Declaring and filling a hidden cell keeps it, and a
cell may be destroyed.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- The bindings of `vs` that are not hidden cells. -/
def erase (vs : List VarState) : List VarState := vs.filter (fun v => !isTempName v.name)

/-- The explicit state `lowered` agrees with the source state `s` on every
field but the variables. Its variables, with the hidden cells left out,
have the names, declared types and access modes of the source's, position
by position. -/
def Erased (s lowered : State) : Prop :=
  Aligned s.vars (erase lowered.vars) ∧ lowered = {s with vars := lowered.vars}

theorem erase_aligned {a b : List VarState} (h : Aligned a b) : Aligned (erase a) (erase b) := by
  have keys := congrArg (List.filter (fun k : Name × Ty × Access => !isTempName k.1)) h
  simp only [List.filter_map] at keys
  exact keys

theorem erase_names (vs : List VarState) : ∀ v ∈ erase vs, isTempName v.name = false := by
  intro v mem
  simpa [erase] using (List.mem_filter.mp mem).2

/-- An erased list holds no hidden cell, so neither does a list aligned
with it. -/
theorem aligned_plain {a b : List VarState} (h : Aligned a b) (plain : ∀ v ∈ b, isTempName v.name = false) :
    ∀ v ∈ a, isTempName v.name = false := by
  intro v mem
  have key : bindingKey v ∈ b.map bindingKey := by
    rw [← show a.map bindingKey = b.map bindingKey from h]; exact List.mem_map_of_mem mem
  obtain ⟨w,inB,same⟩ := List.mem_map.mp key
  have name : w.name = v.name := congrArg Prod.fst same
  rw [← name]; exact plain w inB

theorem Erased.plain {s lowered : State} (r : Erased s lowered) : ∀ v ∈ s.vars, isTempName v.name = false :=
  aligned_plain r.1 (erase_names _)

/-- A source name is found in the same binding with or without the hidden
cells. -/
theorem find_erase (x : Name) (plain : isTempName x = false) (vs : List VarState) :
    vs.find? (·.name == x) = (erase vs).find? (·.name == x) := by
  rw [erase,List.find?_filter]
  congr 1
  funext v
  by_cases same : v.name = x
  · simp [same,plain]
  · simp [same]

/-- The relation survives a step of the source and a step of the explicit
form that each keep the shape of its state. -/
theorem Erased.step {s s' lowered lowered' : State} (r : Erased s lowered) (src : Same s s')
    (low : Same lowered lowered') : Erased s' lowered' := by
  refine ⟨src.1.symm.trans (r.1.trans (erase_aligned low.1)),?_⟩
  have shape := low.2.trans (congrArg (fun st => {st with vars := lowered'.vars}) r.2)
  have source := congrArg (fun st => {st with vars := lowered'.vars}) src.2
  exact shape.trans source.symm

/-- Every visible source binding has its declaration in the explicit
state. -/
theorem Erased.extends {s lowered : State} (r : Erased s lowered) : Extends s lowered := by
  intro x v seen
  have mem : v ∈ s.vars := List.mem_of_find?_eq_some seen
  have name : v.name = x := by simpa using List.find?_some seen
  have plain : isTempName x = false := name ▸ r.plain v mem
  obtain ⟨w,found,ty,access⟩ := r.1.find x v seen
  refine ⟨w,?_,ty,access⟩
  change lowered.vars.find? (·.name == x) = some w
  rw [find_erase x plain]; exact found

/-- A visible binding of a source name in the explicit state has the
declaration of the source's binding. -/
theorem Erased.back {s lowered : State} (r : Erased s lowered) (x : Name) (plain : isTempName x = false)
    (w : VarState) (seen : visible x lowered = some w) :
    ∃ v, visible x s = some v ∧ v.ty = w.ty ∧ v.access = w.access := by
  change lowered.vars.find? (·.name == x) = some w at seen
  rw [find_erase x plain] at seen
  exact r.1.symm.find x w seen

/-- A visible owned variable, a hidden cell among them, may be destroyed. -/
theorem cell_legal (p : Program) (s : State) (x : Name) (v : VarState) (seen : visible x s = some v)
    (owned : v.access = .owned) : Legal p s (.var x) := by
  refine ⟨v,v.ty,seen,?_,rfl,by rw [owned],by rw [owned]; rfl⟩
  rw [placeTy,StateT.run_bind,lookup_visible x s v seen]
  rfl

/-- Replacing the binding found for a name by one with the same name,
declared type and access mode keeps the shape. -/
theorem set_found (s : State) (v w : VarState) (seen : visible v.name s = some v) (name : w.name = v.name)
    (ty : w.ty = v.ty) (access : w.access = v.access) :
    Same s {s with vars := setVar.go w s.vars} := by
  change s.vars.find? (·.name == v.name) = some v at seen
  obtain ⟨_,pre,post,shape,skip⟩ := List.find?_eq_some_iff_append.mp seen
  have skip' : ∀ a ∈ pre, a.name ≠ v.name := by simpa using skip
  refine ⟨?_,rfl⟩
  rw [shape,replace_visible v w name pre post skip']
  simp [Aligned,bindingKey,name,ty,access]

end MojoGrimoire.Check.TypeCleanup
