import MojoGrimoireProofs.Soundness.InitializerGrammar
import MojoGrimoireProofs.Soundness.InitializerBody

/-!
From membership in the shared grammar to the proof rules for initializer
bodies.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {e : Expr} {t : Ty} {p : Place} {args : List Expr}

theorem initializerParams_parts (h : initializerParams prog ps = true) :
    ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false := by
  simpa [initializerParams] using h

theorem initializerActuals_fields (h : initializerActuals args ps = true) :
    ∀ a prm, (a, prm) ∈ args.zip ps → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g) := by
  intro a prm mem conv q g eq
  have arg := List.all_eq_true.mp h (a, prm) mem
  simp [eq, conv] at arg

mutual
theorem initializerExpr_parts : ∀ {a : Expr}, initializerExpr prog name ps a = true →
    InitializerExpr prog name ps a
  | .int k, _ => .int k
  | .bool b, _ => .bool b
  | .place (.var x), h => .var (by simpa [initializerExpr] using h)
  | .place (.field ..), h => .field h
  | .unary _ a, h => by
    simp only [initializerExpr, Bool.and_eq_true] at h
    exact .unary h.1 (initializerExpr_parts (a := a) h.2)
  | .binary _ a b, h => by
    simp only [initializerExpr, Bool.and_eq_true] at h
    exact .binary (initializerExpr_parts h.1) (initializerExpr_parts h.2)
  | .call f args, h => by
    simp only [initializerExpr, opFree, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.any_eq_true] at h
    obtain ⟨⟨⟨other, free, named, _⟩, fd, found, fields, forwards⟩, each⟩ := h
    exact .call other (ordinaryName_callee named) free found (initializerActuals_fields fields) (initializerArgs_parts each) forwards
  | .place (.index ..), h | .place (.transferred _), h | .copy _, h | .transfer _, h | .method .., h
  | .str _, h | .list .., h | .listInit .., h | .withDrops .., h | .temp .., h | .place (.deref ..), h
  | .num _, h | .funRef _, h | .callValue .., h => by cases h

theorem initializerArgs_parts : ∀ {es : List Expr}, initializerArgs prog name ps es = true →
    ∀ a ∈ es, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a
  | [], _ => by simp
  | a :: rest, h => by
    simp only [initializerArgs, Bool.and_eq_true] at h
    intro b mem
    rcases List.mem_cons.mp mem with eq | other
    · rw [eq]
      intro scalar
      exact initializerExpr_parts (by simpa only [scalar, Bool.or_false] using h.1)
    · exact initializerArgs_parts h.2 b other
end

theorem initializerAtom_parts (h : initializerAtom ps t e = true) : InitializerAtom ps e t := by
  rw [initializerAtom.eq_def] at h
  split at h
  · rw [eq_of_beq h]
    exact .int _
  · rw [eq_of_beq h]
    exact .bool _
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨prm, mem, ⟨⟨rfl, rfl⟩, sc⟩⟩ := h
    exact .param mem sc
  · cases h

theorem initializerField_parts (h : initializerField prog name p = some t) : ReceiverField prog name p t := by
  rw [initializerField.eq_def] at h
  split at h
  · split at h
    · rename_i root
      obtain ⟨_, steps⟩ := fieldSteps_of_root (eq_of_beq root) h
      exact ⟨by rwa [← fieldSteps_path steps], fun _ eq => Place.noConfusion eq, h⟩
    · cases h
  · cases h

theorem initializerSource_parts (structs : PlainStructs prog)
    (h : initializerSource prog name ps fresh t e = true) :
    InitializerSource prog name ps fresh e t := by
  simp only [initializerSource, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (atom | ⟨⟨scalar, ordinary⟩, expr⟩) | other
  · exact .atom (initializerAtom_parts atom)
  · exact .effect (initializerParams_parts ordinary) (initializerExpr_parts expr) scalar
  split at other
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at other
    exact .read (initializerField_parts other.2) other.1
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, Option.isNone_iff_eq_none] at other
    obtain ⟨⟨⟨rfl, rfl⟩, unbound⟩, sd, found, ⟨⟨fieldwise, len⟩, each⟩⟩ := other
    have own := ends_of_own (by
      have parts := fieldwise
      simp only [fieldwiseStruct, Bool.and_eq_true, Bool.not_eq_true'] at parts
      exact parts.1.1.1.2.2)
    exact .construct (sd := sd) (structs.declares found own) unbound fieldwise len fun a u mem =>
      initializerAtom_parts (List.all_eq_true.mp each (a, u) mem)
  · cases other

theorem initializerBlock_writes (structs : PlainStructs prog) {fresh : Bool} {body : List Stmt}
    (h : initializerBlock prog name ps fresh body = true) : InitializerWrites prog name ps fresh body := by
  fun_induction initializerBlock prog name ps fresh body
  · exact .nil
  · rename_i ih
    exact .ret (ih h)
  · rename_i ih
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    refine .copy (h.1.imp_right ?_) (ih h.2)
    rintro ⟨⟨conv, x, t⟩, mem, ⟨⟨rfl, rfl⟩, rfl⟩⟩
    exact mem
  · rename_i ih
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, ordinary⟩, each⟩, forwards⟩, fields⟩, rest⟩ := h
    exact .recur (initializerParams_parts ordinary) (initializerArgs_parts each) forwards
      (initializerActuals_fields fields) (ih rest)
  · rename_i ih
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨prm, mem, ⟨⟨⟨rfl, mutableParam⟩, sc⟩, source⟩⟩, rest⟩ := h
    exact .param mem mutableParam sc (initializerSource_parts structs source) (ih rest)
  · rename_i ih
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨u, path, source⟩, rest⟩ := h
    exact .cons (initializerField_parts path) (initializerSource_parts structs source) (ih rest)
  · rename_i l r ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨test, yes⟩, no⟩, rest⟩ := h
    exact .branch (initializerSource_parts structs test) (l yes) (r no) (ih rest)
  · rename_i loop ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨test, inner⟩, rest⟩ := h
    exact .loop (initializerSource_parts structs test) (loop inner) (ih rest)
  · cases h

/-- An eligible initializer belongs to the body grammar from its initial receiver state. -/
theorem initializerEligible_writes {prog : Program} {sd : StructDecl} {fd : FunDecl}
    (structs : PlainStructs prog) (h : initializerEligible prog sd fd = true) :
    InitializerWrites prog sd.name fd.params.tail (!sd.fields.isEmpty) fd.body :=
  initializerBlock_writes structs (Bool.and_eq_true_iff.mp h).2

end MojoGrimoire.Soundness
