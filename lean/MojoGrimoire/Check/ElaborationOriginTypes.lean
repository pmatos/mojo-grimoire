import MojoGrimoire.Check.ElaborationSignatureValidity

/-!
A resolved call that returns a reference has valid parameter types in an accepted program. The proof follows the free, qualified, reflected and ordinary method lookup paths, including the receiver convention.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

abbrev ParamsValid (p : Program) (params : List Param) := ∀ a ∈ params, validTy p a.ty = true

theorem asCallee_valid (p : Program) (fd : FunDecl) (reflected : Bool) (all : ParamsValid p fd.params) : ParamsValid p (asCallee fd reflected).params := by
  cases reflected
  · exact all
  · cases h : fd.params with
    | nil => simpa [asCallee,h] using all
    | cons x xs => cases xs with
      | nil => simpa [asCallee,h] using all
      | cons y ys =>
        intro a mem
        apply all a
        simp only [asCallee,h,List.mem_cons] at mem ⊢
        exact mem.elim (fun e => .inr (.inl e)) (fun e => e.elim .inl (.inr ∘ .inr))

theorem findCallee_valid (p : Program) (ok : checkProgram p = .ok ()) (name : Name) (fd : FunDecl) (found : findCallee p name = some fd) : ParamsValid p fd.params := by
  cases f : findFun p name with
  | some free =>
    simp [findCallee,f] at found
    subst fd
    exact signature_types _ _ (accepted_free ok _ (List.mem_of_find?_eq_some f))
  | none =>
    cases c : calleeMethod name with
    | none => simp [findCallee,f,c] at found
    | some details =>
      obtain ⟨s,m,reflected⟩ := details
      cases st : findStruct p s with
      | none => simp [findCallee,f,c,st] at found
      | some sd =>
        cases me : findMethod sd m with
        | none => simp [findCallee,f,c,st,me] at found
        | some method =>
          simp only [findCallee,f,c,st,Option.bind_some,me,Option.map_some,Option.some.injEq] at found
          subst fd
          exact asCallee_valid p _ _ (signature_types _ _ (accepted_method ok _ (List.mem_of_find?_eq_some st) _ (List.mem_of_find?_eq_some me)))

theorem call_valid (p : Program) (ok : checkProgram p = .ok ()) (name : Name) (sig : Signature) (ret : sig.origin.isSome = true) (found : callSig p name = .ok sig) : ParamsValid p sig.params := by
  cases st : findStruct p name with
  | some sd =>
    cases init : sd.init with
    | some fd => simp only [callSig,st,init] at found; cases found; cases ret
    | none => cases own : sd.fieldwiseInit <;> simp only [callSig,st,init,own,Bool.false_eq_true,ite_false,ite_true] at found <;> cases found; cases ret
  | none =>
    cases f : findCallee p name with
    | some fd =>
      simp only [callSig,st,f] at found
      cases found
      cases h : fd.resultOut with
      | some out =>
        have off : (funSig fd false).origin = none := by simp [funSig, h]
        rw [off] at ret; cases ret
      | none =>
        have same : (funSig fd false).params = fd.params := by simp [funSig, h]
        rw [same]
        exact findCallee_valid p ok name fd f
    | none =>
      simp only [callSig,st,f] at found
      split at found
      · cases found
      · split at found
        · cases found
        · cases c : calleeMethod name <;> simp only [c] at found <;> cases found

theorem sliceMethod_origin (t : Ty) (m : Name) (sig : Signature) (found : sliceMethod t m = some sig) : sig.origin = none := by
  unfold sliceMethod at found
  cases h : sliceOf m <;> cases g : storeOf m <;> simp [h, g] at found <;> subst found <;> rfl

theorem listMethod_origin (t : Ty) (m : Name) (n : Nat) (sig : Signature) (found : listMethod t m n = some sig) : sig.origin = none := by
  unfold listMethod at found
  split at found <;> (try split at found) <;> first
    | exact sliceMethod_origin _ _ _ found
    | (cases found <;> rfl)

theorem arrayMethod_valid (p : Program) (t : Ty) (k : Nat) (m : Name) (sig : Signature)
    (found : arrayMethod t k m = some sig) (ret : sig.origin.isSome = true) : ParamsValid p sig.params := by
  unfold arrayMethod at found
  split at found <;> (try split at found) <;> (try split at found) <;> cases found
  all_goals first
    | (have o := listMethod_origin _ _ _ _ ‹listMethod _ _ _ = some _›; simp only [o] at ret; cases ret)
    | (intro a mem; simp only [List.mem_singleton] at mem; subst mem; rfl)
    | (simp at ret; done)

theorem method_valid (p : Program) (ok : checkProgram p = .ok ()) (t : Ty) (name : Name) (arity : Nat) (sig : Signature) (ret : sig.origin.isSome = true) (found : methodSig p t name arity = .ok sig) : ParamsValid p sig.params := by
  cases t with
  | struct s =>
    cases st : findStruct p s with
    | none => simp only [methodSig,st] at found; cases found
    | some sd =>
      cases me : findMethod sd name with
      | none =>
        simp only [methodSig,st,me] at found
        split at found
        · cases found
        · split at found
          · cases found
          · split at found
            · cases found
            · split at found
              · cases found
              · cases found; cases ret
      | some fd =>
        simp only [methodSig,st,me] at found
        split at found
        · cases found
        · cases found
          cases h : fd.resultOut with
          | some out =>
            have off : (funSig fd true).origin = none := by simp [funSig, h]
            rw [off] at ret; cases ret
          | none =>
            have same : (funSig fd true).params = fd.params.tail := by simp [funSig, h]
            rw [same]
            intro a mem
            exact signature_types p fd (accepted_method ok _ (List.mem_of_find?_eq_some st) _ (List.mem_of_find?_eq_some me)) a (List.mem_of_mem_tail mem)
  | list u =>
    cases hit : listMethod u name arity with
    | some sg =>
      simp only [methodSig,hit] at found
      split at found
      · cases found
      · cases found; rw [listMethod_origin _ _ _ _ hit] at ret; cases ret
    | none =>
      simp only [methodSig,hit] at found
      split at found
      · cases found; simp [seqMethodSig] at ret
      · split at found <;> cases found <;> cases ret
  | array u n =>
    cases hit : arrayMethod u n name with
    | some sg => simp only [methodSig,hit] at found; cases found; exact arrayMethod_valid p _ _ _ _ hit ret
    | none =>
      simp only [methodSig,hit] at found
      split at found
      · cases found; simp [seqMethodSig] at ret
      · split at found <;> cases found <;> cases ret
  | int | bool | str | noneType | unknown =>
    simp only [methodSig] at found
    split at found <;> cases found <;> cases ret

theorem refCallee_valid (p : Program) (accepted : checkProgram p = .ok ()) (env : TyEnv) (e : Expr) (sig : Signature) (args : List Expr)
    (found : refCallee p env e = some (sig,args)) (ret : sig.origin.isSome = true) : ParamsValid p sig.params := by
  cases e <;> simp only [refCallee] at found <;> try cases found
  case call name es =>
    cases c : callSig p name <;> simp [c,Except.toOption] at found
    obtain ⟨rfl,rfl⟩ := found
    exact call_valid _ accepted _ _ ret c
  case method loc name es =>
    cases a : placeTyOf p env loc with
    | none => simp [a] at found
    | some t =>
      cases m : methodSig p t name es.length <;> simp [a,m,Except.toOption] at found
      obtain ⟨rfl,rfl⟩ := found
      exact method_valid _ accepted _ _ _ _ ret m

end MojoGrimoire.Check.TempPrefixPreservation
