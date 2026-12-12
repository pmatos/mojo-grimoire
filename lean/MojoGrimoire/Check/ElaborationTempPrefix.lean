import MojoGrimoire.Check.ElaborationEntry
import MojoGrimoire.Check.ElaborationOriginTypes
import MojoGrimoire.Check.ElaborationTempAllocation
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import MojoGrimoire.Check.EnvCases

/-!
Every immediate temporary-declaration prefix for an accepted source program passes the real block checker in the explicit program’s declaration environment. The exact store contains fresh blank cells and determines the check that remains for the rewritten statement.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

/-- The state after declaring the generated list, stored most recent first. -/
def newState (s : State) (cells : List (Nat × Ty)) :=
  {s with vars := cells.map (fun (d : Nat × Ty) => SlotPreservation.vacant (tempName d.1) d.2 []) ++ s.vars,
          changes := if cells.isEmpty then s.changes else []}

/-- The state has no previously declared hidden name at or beyond this counter. -/
def FreshFrom (start : Nat) (s : State) : Prop :=
  ∀ k, start ≤ k → ∀ v ∈ s.vars, v.name ≠ tempName k

theorem fresh_source_params (fd : FunDecl) (source : fd.sourceSyntax = true) (start : Nat) (s : State)
    (params : s.vars = fd.params.reverse.map paramState) : FreshFrom start s := by
  intro k _ v mem eq
  rw [params] at mem
  obtain ⟨prm, pm, rfl⟩ := List.mem_map.mp mem
  simp only [FunDecl.sourceSyntax,Bool.and_eq_true] at source
  have flags := List.all_eq_true.mp source.1.1.2 prm (List.mem_reverse.mp pm)
  simp only [EntryPreservation.paramName] at eq
  simp [eq,isTempName_tempName] at flags

theorem Allocates.next_fresh {p : Program} {s : State} {start : Nat} {out : Temps}
    (allocated : Allocates p (start,[]) out) (initial : FreshFrom start s) :
    FreshFrom out.1 (newState s out.2) := by
  intro k beyond v mem
  simp only [newState,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨d,hd,rfl⟩ | source
  · intro same
    have eq := tempName_injective same
    have lt := allocated.bounded d hd
    omega
  · exact initial k (Nat.le_trans allocated.counters beyond) v source

theorem push_after (m : CheckM Unit) (v : VarState) (s t : State) (ok : m.run s = .ok ((),t)) :
 (do m; modify (fun (st : State) => {st with vars := v :: st.vars})).run s = .ok ((),{t with vars := v :: t.vars}) := by
  rw [StateT.run_bind,ok]
  rfl

theorem declare_blank (p : Program) (sig : FunDecl) (s : State) (x : Name) (ty : Ty) (named : x ≠ "_")
    (visible : ∀ v ∈ s.vars, v.name ≠ x) (valid : declarableTy p ty = true) (ordinary : ty.hidden = none) :
  (checkBlock p sig [.decl x ty none]).run s = .ok ((),{s with vars := SlotPreservation.vacant x ty [] :: s.vars, changes := []}) := by
  have absent : ¬ ∃ (v : VarState), v ∈ s.vars ∧ v.name = x := fun ⟨v, h, eq⟩ => visible v h eq
  rw [SlotPreservation.checkBlock_singleton]
  simp only [checkStmt, checkSimple_decl _ _ _ _ _ named]
  have input : (checkDeclInput p x ty none).run {s with changes := []} = .ok ((), {s with changes := []}) := by
    simp [checkDeclInput, rejectTypeName, typeNameError, ordinary, valid,
      unknownTyName_eq_none_of_declarable, StateT.run_bind, absent]
    rfl
  exact push_after _ (SlotPreservation.vacant x ty []) _ _ input

theorem tempDecls_checked {definitions : Program} (p : Program) (sig : FunDecl) (s : State) (start : Nat) (out : Temps)
    (alloc : Allocates definitions (start,[]) out) (initial : FreshFrom start s)
    (valid : ∀ d ∈ out.2, declarableTy p d.2 = true ∧ d.2.hidden = none) :
    (checkBlock p sig (tempDecls out.2)).run s = .ok ((),newState s out.2) := by
  induction alloc with
  | same => simp [tempDecls,checkBlock,newState];rfl
  | @issue n cells h ty _ ih =>
    have past := ih (fun d mem => valid d (List.mem_cons_of_mem _ mem))
    have new := valid (n,ty) List.mem_cons_self
    have fresh := h.next_fresh initial n (Nat.le_refl _)
    change (checkBlock p sig (tempDecls ((n,ty)::cells))).run s = _
    have ds : tempDecls ((n,ty)::cells) = tempDecls cells ++ [.decl (tempName n) ty none] := by simp [tempDecls]
    rw [ds,SlotPreservation.checkBlock_append,StateT.run_bind,past]
    change (checkBlock p sig [.decl (tempName n) ty none]).run (newState s cells) = _
    rw [declare_blank p sig _ _ _ (SlotPreservation.tempName_ne_discard n) fresh new.1 new.2]
    rfl



theorem declarable_not_hidden (p : Program) (source : p.IsSource) (t : Ty) (valid : declarableTy p t = true) : t.hidden = none := by
  induction t using Ty.ind with
  | int | bool | str | noneType | unknown => rfl
  | fn ps r _ ihps ihr =>
    replace valid : validParams p ps = true ∧ (r = .noneType ∨ validTy p r = true) := by
      simp [declarableTy, elemBase, validTy] at valid
      exact valid.2
    have params : ps.hidden = none :=
      (FnParams.hidden_eq_none_iff ps).mpr fun t mem =>
        ihps t mem (by simp [declarableTy, (validParams_iff p ps).mp valid.1 t mem])
    have result : r.hidden = none := by
      rcases valid.2 with none | ok
      · subst none; rfl
      · exact ihr (by simp [declarableTy, ok])
    simp [Ty.hidden, params, result]
  | list t ih => exact ih valid
  | array t _ ih => exact ih valid
  | struct s =>
    simp only [Ty.hidden]
    split
    · rename_i h
      obtain ⟨suffix,hs⟩ := String.startsWith_string_iff.mp h
      have name : s = "$" ++ String.ofList suffix := by
        apply String.toList_inj.mp
        simpa [String.toList_append] using hs.symm
      subst s
      simp [declarableTy,elemBase,validTy,findStruct,source.findHidden] at valid
    · rfl
theorem issued_declarable {p : Program} (ok : checkProgram p = .ok ()) {k : Nat} {out : Temps} (h : Allocates p (k,[]) out) :
  ∀ d ∈ out.2, declarableTy p d.2 = true := by
  induction h with
  | same => simp
  | @issue n cells h ty origin ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · obtain ⟨env,e,sig,args,os,found,ret,prm,pm,_,rfl⟩ := origin
      have valid := refCallee_valid p ok env e sig args found (by simp [ret]) prm pm
      simp [declarableTy,valid]
    · exact ih d earlier

/-- The immediate prefix for this statement ends with precisely one statement,
which may itself contain nested blocks and their prefixes. -/
def HasPrefix (p : Program) (start : Nat) (stmts : List Stmt) :=
  ∃ (out : Temps) (lowered : Stmt), Allocates p (start,[]) out ∧ stmts = tempDecls out.2 ++ [lowered]

theorem raw_prefix (p : Program) (k : Nat) (st : Stmt) : HasPrefix p k [st] := ⟨(k,[]),st,.same,rfl⟩

theorem statement_prefix (p : Program) (env : TyEnv) (start : Nat) (stmt : Stmt) :
    HasPrefix p start (tempStmt p env start stmt).1 := by
  cases stmt with
  | decl x t init => cases init with
    | none => exact raw_prefix _ _ _
    | some e => exact ⟨_,_,expr_allocates p env (start,[]) e,rfl⟩
  | refDecl x e | expr e | discard e => exact ⟨_,_,expr_allocates p env (start,[]) e,rfl⟩
  | assign loc e => exact ⟨_,_,(place_allocates p env (start,[]) loc).trans (expr_allocates p env _ e),rfl⟩
  | print args => exact ⟨_,_,args_allocates p env [] (start,[]) args (by simp),rfl⟩
  | ret e => cases e with
    | none => exact raw_prefix _ _ _
    | some e => exact ⟨_,_,expr_allocates p env (start,[]) e,rfl⟩
  | ifElse c a b | whileLoop c a => exact ⟨_,_,expr_allocates p env (start,[]) c,rfl⟩
  | pass | loopExit _ | drop _ | dropIfPresent _ => exact raw_prefix _ _ _

/-- For every accepted source, all the generated hidden declarations that immediately
precede a statement pass their real name and type checks. Only the single rewritten
statement remains to be checked, from the precise state containing the blank cells. -/
def ChecksPrefix (definitions target : Program) (fd : FunDecl) (env : TyEnv) (start : Nat) (stmt : Stmt) (s : State) : Prop :=
    ∃ (out : Temps) (lowered : Stmt), Allocates definitions (start,[]) out ∧ FreshFrom out.1 (newState s out.2) ∧
      (tempStmt definitions env start stmt).1 = tempDecls out.2 ++ [lowered] ∧
      (checkBlock target fd (tempDecls out.2)).run s = .ok ((),newState s out.2) ∧
      (checkBlock target fd (tempStmt definitions env start stmt).1).run s =
        (checkBlock target fd [lowered]).run (newState s out.2)

theorem generated_prefix_checks (source : SourceProgram) (accepted : checkProgram source.core = .ok ())
    (fd : FunDecl) (env : TyEnv) (start : Nat) (stmt : Stmt) (s : State)
    (fresh : FreshFrom start s) :
    ChecksPrefix source.core (elaborateSource source).core fd env start stmt s := by
  obtain ⟨out,next,allocated,code⟩ := statement_prefix source.core env start stmt
  have valid := issued_declarable accepted allocated
  have declarations :=  tempDecls_checked (elaborateSource source).core fd s start out allocated fresh (fun d hd =>
    ⟨(DeclPreservation.declarableTy_eq source.core d.2).trans (valid d hd),declarable_not_hidden _ source.source d.2 (valid d hd)⟩)
  refine ⟨out,next,allocated,allocated.next_fresh fresh,code,declarations,?_⟩
  rw [code,SlotPreservation.checkBlock_append,StateT.run_bind,declarations]
  rfl

/-- The explicit program returned by the source entry accepts the generated
prefix in its own declaration environment. -/
theorem checkedSource_prefix (source : SourceProgram) (ir : ElaboratedProgram) (ok : checkSource source = .ok ir)
    (fd : FunDecl) (env : TyEnv) (start : Nat) (stmt : Stmt) (s : State) (fresh : FreshFrom start s) :
    ChecksPrefix source.core ir.core fd env start stmt s := by
  rw [checkSource_eq] at ok
  cases verdict : checkProgram source.core with
  | error err => rw [verdict] at ok; cases ok
  | ok uv => rw [verdict] at ok; cases ok; exact generated_prefix_checks source verdict fd env start stmt s fresh

end MojoGrimoire.Check.TempPrefixPreservation
