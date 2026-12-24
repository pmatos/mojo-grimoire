import MojoGrimoireProofs.Soundness.StructFunctions
import MojoGrimoireProofs.Check.KeepFragments

/-!
The scalar fragment, the first version of the list-local fragment and
the original fieldwise struct fragment have plain statements. So
`checkStmt_settles` and `checkScope_plain` apply to each of their bodies.
The shared grammar also allows element assignment, `append`, `pop` and
whole-list assignment. These statements lie outside the plain grammar.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core MojoGrimoire.Soundness StructFunctions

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
  listStmt_plain { structs := [], funs := [] } [] st (listStmt_of_scalar _ st h).1

theorem scalarBlock_plain (b : List Stmt) (h : scalarBlock b = true) : plainBlock b = true :=
  listBlock_plain { structs := [], funs := [] } [] b (listBlock_of_scalar _ b h).1

end MojoGrimoire.Check.Untouched
