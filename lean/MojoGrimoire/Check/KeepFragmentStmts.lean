import MojoGrimoire.Check.KeepFragments

/-!
The statements of the soundness fragments are plain: those of the scalar
fragment, of the fragment of list locals, of the fragment that the
operand grammar of struct parameters gives, and of the fragment of
read-only struct parameters. So `checkStmt_settles` and
`checkScope_plain` apply to each of their bodies.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 apply
the statement induction of `MojoGrimoire.Check.KeepBlock` to these
bodies through this module.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core MojoGrimoire.Soundness StructFunctions

mutual
theorem scalarStmt_plain : (st : Stmt) → scalarStmt st = true → plainStmt st = true
  | .pass, _ | .ret none, _ => rfl
  | .expr e, h => by
    cases e with
    | call f args => simp only [scalarStmt] at h; simp only [plainStmt]; exact scalarExpr_plain _ h
    | _ => simp [scalarStmt] at h
  | .ret (some e), h => by simp only [scalarStmt] at h; simp only [plainStmt]; exact scalarExpr_plain e h
  | .decl _ _ init, h => by
    simp only [scalarStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact plainInit_of_all scalarExpr_plain init h.2
  | .assign (.var _) e, h => by simp only [scalarStmt] at h; simp only [plainStmt]; exact scalarExpr_plain e h
  | .print args, h => by
    simp only [scalarStmt, List.all_eq_true] at h
    simp only [plainStmt]
    exact (plainArgs_iff args).mpr fun e mem => scalarExpr_plain e (h e mem)
  | .ifElse c yes no, h => by
    simp only [scalarStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨⟨scalarExpr_plain c h.1.1, scalarBlock_plain yes h.1.2⟩, scalarBlock_plain no h.2⟩
  | .whileLoop c body, h => by
    simp only [scalarStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨scalarExpr_plain c h.1, scalarBlock_plain body h.2⟩
  | .assign (.field ..) _, h | .assign (.index ..) _, h | .assign (.transferred _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by simp [scalarStmt] at h

theorem scalarBlock_plain : (b : List Stmt) → scalarBlock b = true → plainBlock b = true
  | [], _ => rfl
  | st :: rest, h => by
    simp only [scalarBlock, Bool.and_eq_true] at h
    simp only [plainBlock, Bool.and_eq_true]
    exact ⟨scalarStmt_plain st h.1, scalarBlock_plain rest h.2⟩
end

mutual
theorem listStmt_plain (prog : Program) (L : List Name) :
    (st : Stmt) → listStmt prog L st = true → plainStmt st = true
  | .pass, _ | .ret none, _ => rfl
  | .expr e, h => by
    cases e with
    | call f args =>
      simp only [listStmt, Bool.and_eq_true] at h
      simp only [plainStmt]
      exact scalarExpr_plain _ h.1
    | _ => simp [listStmt] at h
  | .ret (some e), h => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact scalarExpr_plain e h.1
  | .decl _ t init, h => by
    simp only [listStmt] at h
    simp only [plainStmt]
    split at h
    · exact listInit_plain prog t init (Bool.and_eq_true_iff.mp h).1
    · exact plainInit_of_all (fun e each => scalarExpr_plain e (Bool.and_eq_true_iff.mp each).1) init
        (Bool.and_eq_true_iff.mp h).2
  | .assign (.var _) e, h => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact scalarExpr_plain e h.1
  | .print args, h => by
    simp only [listStmt, List.all_eq_true] at h
    simp only [plainStmt]
    exact (plainArgs_iff args).mpr fun e mem => scalarExpr_plain e (Bool.and_eq_true_iff.mp (h e mem)).1
  | .ifElse c yes no, h => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨⟨scalarExpr_plain c h.1.1.1, listBlock_plain prog L yes h.1.2⟩, listBlock_plain prog L no h.2⟩
  | .whileLoop c body, h => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨scalarExpr_plain c h.1.1, listBlock_plain prog L body h.2⟩
  | .assign (.field ..) _, h | .assign (.index ..) _, h | .assign (.transferred _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by simp [listStmt] at h

theorem listBlock_plain (prog : Program) (L : List Name) :
    (b : List Stmt) → listBlock prog L b = true → plainBlock b = true
  | [], _ => rfl
  | st :: rest, h => by
    simp only [listBlock, Bool.and_eq_true] at h
    simp only [plainBlock, Bool.and_eq_true]
    exact ⟨listStmt_plain prog L st h.1, listBlock_plain prog L rest h.2⟩
end

mutual
theorem opStmt_plain (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (st : Stmt) → opStmt prog L P st = true → plainStmt st = true
  | .pass, _ | .ret none, _ => rfl
  | .expr e, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact opExpr_plain prog P e h.1
  | .ret (some e), h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact opExpr_plain prog P e h.1
  | .decl _ t init, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    have rest := h.2
    split at rest
    · exact opListInit_plain prog L P t init rest
    · exact plainInit_of_all (fun e each => opExpr_plain prog P e (Bool.and_eq_true_iff.mp each).1) init
        (Bool.and_eq_true_iff.mp rest).2
  | .assign (.var _) e, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact opExpr_plain prog P e h.1.2
  | .print args, h => by
    simp only [opStmt, List.all_eq_true] at h
    simp only [plainStmt]
    exact (plainArgs_iff args).mpr fun e mem => opExpr_plain prog P e (Bool.and_eq_true_iff.mp (h e mem)).1
  | .ifElse c yes no, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨⟨opExpr_plain prog P c h.1.1.1, opBlock_plain prog L P yes h.1.2⟩, opBlock_plain prog L P no h.2⟩
  | .whileLoop c body, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨opExpr_plain prog P c h.1.1, opBlock_plain prog L P body h.2⟩
  | .assign (.field ..) _, h | .assign (.index ..) _, h | .assign (.transferred _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by simp [opStmt] at h

theorem opBlock_plain (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (b : List Stmt) → opBlock prog L P b = true → plainBlock b = true
  | [], _ => rfl
  | st :: rest, h => by
    simp only [opBlock, Bool.and_eq_true] at h
    simp only [plainBlock, Bool.and_eq_true]
    exact ⟨opStmt_plain prog L P st h.1, opBlock_plain prog L P rest h.2⟩
end

mutual
theorem structStmt_plain (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (st : Stmt) → structStmt prog L P st = true → plainStmt st = true
  | .pass, _ | .ret none, _ => rfl
  | .expr e, h => by
    cases e with
    | call f args =>
      simp only [structStmt, Bool.and_eq_true] at h
      simp only [plainStmt]
      exact fieldExpr_plain prog P _ h.1
    | _ => simp [structStmt] at h
  | .ret (some e), h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact fieldExpr_plain prog P e h.1
  | .decl _ t init, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    have rest := h.2
    split at rest
    · exact listInit_plain prog t init (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).1).1
    · exact plainInit_of_all (fun e each => fieldExpr_plain prog P e (Bool.and_eq_true_iff.mp each).1) init
        (Bool.and_eq_true_iff.mp rest).2
  | .assign (.var _) e, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [plainStmt]
    exact fieldExpr_plain prog P e h.1.2
  | .print args, h => by
    simp only [structStmt, List.all_eq_true] at h
    simp only [plainStmt]
    exact (plainArgs_iff args).mpr fun e mem =>
      fieldExpr_plain prog P e (Bool.and_eq_true_iff.mp (h e mem)).1
  | .ifElse c yes no, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨⟨fieldExpr_plain prog P c h.1.1.1, structBlock_plain prog L P yes h.1.2⟩,
      structBlock_plain prog L P no h.2⟩
  | .whileLoop c body, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [plainStmt, Bool.and_eq_true]
    exact ⟨fieldExpr_plain prog P c h.1.1, structBlock_plain prog L P body h.2⟩
  | .assign (.field ..) _, h | .assign (.index ..) _, h | .assign (.transferred _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by simp [structStmt] at h

theorem structBlock_plain (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (b : List Stmt) → structBlock prog L P b = true → plainBlock b = true
  | [], _ => rfl
  | st :: rest, h => by
    simp only [structBlock, Bool.and_eq_true] at h
    simp only [plainBlock, Bool.and_eq_true]
    exact ⟨structStmt_plain prog L P st h.1, structBlock_plain prog L P rest h.2⟩
end

end MojoGrimoire.Check.Untouched
