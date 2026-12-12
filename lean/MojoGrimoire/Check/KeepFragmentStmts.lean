import MojoGrimoire.Soundness.StructFunctions
import MojoGrimoire.Check.KeepFragments

/-!
The statements of three soundness fragments are plain: those of the
scalar fragment, of the first version of the fragment of list locals,
and of the fragment of
read-only struct parameters. So `checkStmt_settles` and
`checkScope_plain` apply to each of their bodies. The statements that
the shared operand grammar of struct parameters adds to change a list,
an element assignment, `append`, `pop` and the assignment of a whole
list, are not plain yet.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core MojoGrimoire.Soundness StructFunctions

theorem fieldExpr_plain (prog : Program) (P : List (Name × Ty)) (e : Expr)
    (h : fieldExpr prog P e = true) : plainExpr e = true :=
  opExpr_plain prog P e (fieldExpr_ops prog P e h)

theorem fieldArgs_plain (prog : Program) (P : List (Name × Ty)) (es : List Expr)
    (h : fieldArgs prog P es = true) : plainArgs es = true :=
  opArgs_plain prog P es (opActuals_of_args (fieldArgs_ops prog P es h) [])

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

theorem scalarStmt_plain (st : Stmt) (h : scalarStmt st = true) : plainStmt st = true :=
  listStmt_plain ⟨[], [], []⟩ [] st (listStmt_of_scalar _ st h).1

theorem scalarBlock_plain (b : List Stmt) (h : scalarBlock b = true) : plainBlock b = true :=
  listBlock_plain ⟨[], [], []⟩ [] b (listBlock_of_scalar _ b h).1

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
