import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Elab.Source

/-!
The checker takes source terms through their single elaboration and
directly rechecks explicit terms at the output of that phase (#38, #459).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- Accepts or rejects source with the executable checker. On success it
returns the elaboration used by instantiation. -/
def checkSource (p : SourceProgram) : Except Rejection ElaboratedProgram :=
  (checkedElaboration p.core).map (⟨·⟩)

/-- Runs all three tiers on explicit terms. Type and flow see the ownership
operations in these terms, and instantiation uses the drops already present.
A variable moved out at its last use is read as the transfer it is
(`unmoveProgram`, #1594). -/
def checkElaborated (ir : ElaboratedProgram) : Except Rejection Unit :=
  checkTiers (unmoveProgram ir.core) (Thunk.pure (unmoveProgram ir.core)) false

/-- The typed source entry returns the same verdict as the source checker,
and the exact single elaboration on success. -/
theorem checkSource_eq (p : SourceProgram) :
    checkSource p = (checkProgram p.core).map (fun _ => elaborateSource p) := by
  rw [checkSource, checkedElaboration_eq]
  cases checkProgram p.core <;> rfl

namespace DeclPreservation

/-- An overloaded initializer of an elaborated struct is the elaboration of
the one that the source has. -/
theorem variant_eq (p : Program) (sd : StructDecl) (k : Nat) :
    (elabStruct p sd).variant k = (sd.variant k).map (elabStruct p) := by
  have earlier : (elabStruct p sd).earlierInits = sd.earlierInits := rfl
  let named (fd : FunDecl) := initName fd.name && fd.name == overloadName "__init__" k
  have found : (elabStruct p sd).methods.find? named =
      (sd.methods.find? named).map fun fd => elabMoved p fd (init := initName fd.name) (owner := some sd.name) := by
    simp only [elabStruct, List.find?_map]
    rfl
  have deinit (init : Option FunDecl) :
      elabDeinit p { sd with init } = elabDeinit p sd := rfl
  simp only [StructDecl.variant, earlier]
  change (match (elabStruct p sd).methods.find? named with | some fd => _ | none => _) =
    (match sd.methods.find? named with | some fd => _ | none => _ : Option StructDecl).map _
  rw [found]
  cases h : sd.methods.find? named with
  | none =>
    cases hi : sd.init <;> simp only [Option.map, elabStruct, hi, Option.isSome] <;> split <;>
      simp_all
  | some fd =>
    have both : named fd = true := List.find?_some h
    have name : initName fd.name = true := (Bool.and_eq_true _ _ |>.mp both).1
    simp [elabStruct, name, deinit]

/-- The selected struct is the elaboration of the exact source declaration. -/
theorem findStruct_eq (p : Program) (s : Name) :
    findStruct (elabProgram p) s = (findStruct p s).map (elabStruct (withLent p)) := by
  have found (n : Name) : (elabProgram p).structs.find? (·.name == n) =
      (p.structs.find? (·.name == n)).map (elabStruct (withLent p)) := by
    simp only [elabProgram, List.find?_map]
    rfl
  simp only [findStruct, found]
  generalize heldStruct s = s
  cases p.structs.find? (·.name == s) with
  | some sd => rfl
  | none =>
    cases overloadIndex s with
    | none => rfl
    | some k =>
      cases p.structs.find? (·.name == baseName s) with
      | none => rfl
      | some sd => exact variant_eq (withLent p) sd k

theorem copyingOf_eq (p : Program) (t : Ty) : copyingOf (elabProgram p) t = copyingOf p t := by
  induction t using Ty.ind with
  | struct s => simp [copyingOf, dataStruct, errorTy, findStruct_eq]; cases findStruct p s <;> rfl
  | list _ ih | array _ _ ih => simp [copyingOf, ih]
  | num _ | bool | str | string | noneType | unknown | listIter _ _ _ | fn _ _ _ _ _ => rfl

theorem namesOneOf_eq (p : Program) (wanted : List Name) (n : Nat) (ks : List Name) :
    namesOneOf (elabProgram p) wanted n ks = namesOneOf p wanted n ks := by
  induction n generalizing ks with
  | zero => rfl
  | succ n ih =>
    simp only [namesOneOf, findStruct_eq]
    congr 1; funext k
    cases findStruct p k with
    | none => rfl
    | some sd => simp only [Option.map, Option.any, ih]; rfl

theorem orphansOf_eq (p : Program) (near : List String) (n : Nat) (ks : List Name) :
    (elabProgram p).orphansOf near n ks = p.orphansOf near n ks := by
  induction n generalizing ks with
  | zero => rfl
  | succ n ih =>
    have parents (k : Name) :
        ((elabProgram p).structs.find? fun sd => sd.trait && sd.name == k).map (·.conformances) =
          (p.structs.find? fun sd => sd.trait && sd.name == k).map (·.conformances) := by
      simp only [elabProgram, List.find?_map, Option.map_map]
      rfl
    simp only [Program.orphansOf, ih, parents]
    rfl

/-- Elaboration keeps what each extension gives. -/
theorem holdsGiven_eq (p : Program) (t : Ty) (k : Name) :
    (elabProgram p).holdsGiven t k = p.holdsGiven t k := by
  have length : (elabProgram p).structs.length = p.structs.length := by simp [elabProgram]
  have extensions : (elabProgram p).extensions = p.extensions := by
    simp only [Program.extensions, orphansOf_eq, length]
    rfl
  cases t with
  | struct s =>
    simp only [Program.holdsGiven, Program.isGiven, Program.extensionsOf, extensions]
    rfl
  | _ => rfl

theorem equatable_eq (p : Program) (t : Ty) :
    equatable (elabProgram p) t = equatable p t := by
  induction t using Ty.ind with
  | struct s =>
    have length : (elabProgram p).structs.length = p.structs.length := by simp [elabProgram]
    simp only [equatable, findStruct_eq, length, namesOneOf_eq]; cases findStruct p s <;> rfl
  | list _ ih | array _ _ ih => simp only [equatable, ih, holdsGiven_eq]
  | listIter _ l ih => cases l <;> simp only [equatable, ih, holdsGiven_eq]
  | num _ | bool | str | string | noneType | unknown | fn _ _ _ _ _ => rfl

/-- Elaboration preserves both nested comparisons and list iteration errors. -/
theorem equalityEvents_eq (p : Program) (m : Name) (t : Ty) :
    equalityEvents (elabProgram p) m t = equalityEvents p m t := by
  induction t using Ty.ind generalizing m <;> simp only [equalityEvents, *]

/-- Every derived equality operation keeps the same field requirements
and calls the same methods in instantiation order. -/
theorem derivedEqualities_eq (p : Program) :
    derivedEqualities (elabProgram p) = derivedEqualities p := by
  have hs : (elabProgram p).structs = p.structs.map (elabStruct (withLent p)) := rfl
  simp only [derivedEqualities, hs, List.filterMap_map, Function.comp_def, elabStruct,
    equatable_eq, equalityEvents_eq]
  rfl

end DeclPreservation

/-- Elaborating bodies preserves the destructor selected for every type. -/
theorem destructorOf_elabProgram (p : Program) (t : Ty) :
    destructorOf (elabProgram p) t = destructorOf p t := by
  induction t using Ty.ind with
  | struct n =>
    simp only [destructorOf, DeclPreservation.findStruct_eq]
    cases findStruct p n with
    | none => rfl
    | some sd => simp [elabStruct]
  | list _ ih | array _ _ ih => exact ih
  | listIter _ k ih => cases k <;> first | rfl | exact ih
  | num _ | bool | str | string | noneType | unknown | fn _ _ _ _ _ => rfl

/-- Elaboration preserves the synthesized destructor bodies, including
the order in which they invoke their fields' destructors. -/
theorem synthesizedDestructors_elabProgram (p : Program) :
    synthesizedDestructors (elabProgram p) = synthesizedDestructors p := by
  have hs : (elabProgram p).structs = p.structs.map (elabStruct (withLent p)) := rfl
  simp only [synthesizedDestructors, hs, List.filterMap_map, Function.comp_def, elabStruct,
    Option.isSome_map, destructorOf_elabProgram]

/-- For every source program and either index policy, instantiation of its
explicit result agrees with the source instantiation tier. This includes
rejection locations and destructor call order. -/
theorem checkInstBodies_elaborateSource (p : SourceProgram) (strict : Bool) :
    checkInstBodies (elaborateSource p).core (elaborateSource p).core strict =
      checkInst p.core strict := by
  simp only [elaborateSource, checkInst, checkInstBodies, synthesizedDestructors_elabProgram,
    DeclPreservation.derivedEqualities_eq]
  rfl

/-- A program without values that must be destroyed by a call is checked alike
whatever explicit bodies stand by for them. -/
theorem checkTiers_edged (p : Program) (bodies edged edged' : Thunk Program) (e : anyExplicit p = false) :
    checkTiers p bodies false edged = checkTiers p bodies false edged' := by
  have same : (bodyEnds p edged).abandonedAt = (bodyEnds p edged').abandonedAt := by
    funext w
    simp [bodyEnds, BodyEnds.abandonedAt, Thunk.get, e]
  unfold checkTiers
  rw [same]

/-- When elaboration preserves all terms, checking the explicit result gives
the same verdict as checking source. Fragments can establish this by proving
that none of their values require inserted ownership operations. A program
with values that must be destroyed by a call is checked further on its source
(`anyExplicit`, #2051). -/
theorem checkElaborated_of_fixed (p : SourceProgram) (h : (elaborateSource p).core = p.core)
    (e : anyExplicit p.core = false) :
    checkElaborated (elaborateSource p) = checkProgram p.core := by
  change elabProgram p.core = p.core at h
  change checkTiers (unmoveProgram (elabProgram p.core))
      (Thunk.pure (unmoveProgram (elabProgram p.core))) false =
    checkTiers p.core (Thunk.mk fun _ => elabProgram p.core) false (Thunk.mk fun _ => edgedProgram p.core)
  rw [h, unmoveProgram_source]
  exact checkTiers_edged p.core _ _ _ e

end MojoGrimoire.Check
