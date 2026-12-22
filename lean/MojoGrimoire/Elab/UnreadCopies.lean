import MojoGrimoire.Elab.Return
import MojoGrimoire.Elab.Strip

/-!
Copies that nothing reads (#1594, rule 3 of `tests/sweep/transfers/README.md`).

A copy that only fills a whole variable is not made when nothing uses what
the variable then holds, on any path, before it is assigned again or ends:
`var y = x` with `y` never read runs no copy initializer, and no destructor
for `y`. What the initializer reads to find the place still runs, and its
type must be copyable all the same. The exception is a bit copy of a type
that is not register-passable (`bitCopied`), which is made and destroyed, as
it is at a last use. Reading or changing `y`, or a part of
it, is a use, and so is `_ = y`.

Elaboration has already put the death of such a variable right after the
statement that fills it. This pass takes the two as one, `unmadeOf y e`,
which leaves `y` with no value.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the value `e` of a declaration or an assignment is copied from
where it is: a place, a call that returns a reference, or the element that a
`for` over a borrowed container visits. -/
def copiesFrom (prog : Program) (env : TyEnv) : Expr → Bool
  | .place _ => true
  | .withDrops e pre early post => (Expr.withDrops e pre early post).movedVar?.isNone && copiesFrom prog env e
  | .call f _ => (callSig prog f).toOption.any (·.origin.isSome)
  | .method p m es => m == "$element" || (methodSigOn prog env p m es.length).any (·.origin.isSome)
  | _ => false

/-- The statements `rest` without the destruction of the variable `y`, if it
is among the destructions that they start with. -/
def withoutDrop (y : Name) : List Stmt → Option (List Stmt)
  | .drop p :: rest => if p == .var y then some rest else (withoutDrop y rest).map (.drop p :: ·)
  | _ => none

/-- The statement `s`, before the statements `rest` of its block, when it
copies a value into a variable that dies at once: the copy is not made
(`unmadeOf`). -/
def unmadeCopy (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : Option (List Stmt) :=
  match s with
  | .decl y t (some e) =>
    if copiesFrom prog env e && !isTempName y && !bitCopied prog t then
      (withoutDrop y rest).map (.decl y t (some (unmadeOf y e)) :: ·)
    else none
  | .assign (.var y) e =>
    if copiesFrom prog env e && !(env.lookup y).any (bitCopied prog) then
      (withoutDrop y rest).map (.assign (.var y) (unmadeOf y e) :: ·)
    else none
  | _ => none

/-- Leaving out a destruction leaves what erasing them all leaves. -/
theorem stripBlock_withoutDrop {y : Name} {rest rest' : List Stmt} (h : withoutDrop y rest = some rest') :
    stripBlock rest' = stripBlock rest := by
  induction rest generalizing rest' with
  | nil => cases h
  | cons s rest ih =>
    unfold withoutDrop at h
    split at h
    · rename_i p tail eq
      cases eq
      split at h
      · cases h
        simp [stripBlock, stripStmt]
      · obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [stripBlock, ih hm]
    · cases h

/-- A copy that is not made erases to the copy. -/
theorem stripBlock_unmadeCopy {prog : Program} {env : TyEnv} {s : Stmt} {rest out : List Stmt}
    (h : unmadeCopy prog env s rest = some out) : stripBlock out = stripStmt s ++ stripBlock rest := by
  unfold unmadeCopy at h
  split at h
  all_goals first
    | (split at h
       · obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
         simp [stripBlock, stripStmt, unmadeOf, stripExpr, stripBlock_withoutDrop hm]
       · cases h)
    | cases h

end MojoGrimoire.Elab
