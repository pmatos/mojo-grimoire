import MojoGrimoire.Elab.Return
import MojoGrimoire.Elab.Strip
import MojoGrimoire.Elab.TryEarly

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

A call builds the value of a new variable in the variable. When nothing uses
it, `var y = f(T(1))`, the value dies as the call ends: after the `var`
parameters that die there, and before the temporaries that the call borrowed
(`unreadOf`, #1592). A call that may raise builds its value elsewhere and
moves it in once it has returned, so its temporaries die first. So they do
before the value of an assignment, and before one that some path still uses.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `e` is a call of a function, a method or an initializer that does
not raise itself, whatever its operands do: it builds its result where the
result goes, so a result that a new variable takes and that dies at once dies
as the call ends (`unreadOf`). What a case of a `union` gives away
(`$takeFirst`), and the error that a handler takes (`$caught`), move into
their variables all the same. -/
def buildsResult (prog : Program) : Expr → Bool
  | .withDrops e .. => buildsResult prog e
  | .call f _ => !callRaises prog f && f != caughtCall
  | .method _ "$takeFirst" _ => false
  | .method _ m _ => !methodRaises prog m
  | .callValue (.fn _ _ effect) _ _ => effect != .mayRaise
  | .copy _ | .listInit _ [_] => true
  | _ => false

/-- The statements `rest` without the destruction of the variable `y`, if it
is among the destructions that they start with. -/
def withoutDrop (y : Name) : List Stmt → Option (List Stmt)
  | .drop p :: rest => if p == .var y then some rest else (withoutDrop y rest).map (.drop p :: ·)
  | _ => none

/-- Whether `e` copies through a pointer that may point to the variable `y`
itself: that copy is made all the same (#1822). -/
def copiesItself (prog : Program) (env : TyEnv) (y : Name) : Expr → Bool
  | .withDrops e _ _ _ => copiesItself prog env y e
  | .method p m _ => pointeeMethod m && ((placeTyOf prog env p).filter isPointer).any fun t =>
      (originParts t).any (·.root == y)
  | _ => false

/-- The statement `s`, before the statements `rest` of its block, when it
copies a value into a variable that dies at once: the copy is not made
(`unmadeOf`), or when a call builds the value there (`unreadOf`). A bit copy of
what a returned reference points to is made once the call is done. `y = y`
copies nothing (`assignsSelf`). -/
def unmadeCopy (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : Option (List Stmt) :=
  match s with
  | .decl y t (some e) =>
    if copiesFrom prog env e && !isTempName y && !bitCopied prog t then
      (withoutDrop y rest).map (.decl y t (some (unmadeOf y e)) :: ·)
    else if buildsResult prog e && !copiesFrom prog env e && !isTempName y then
      (withoutDrop y rest).map (.decl y t (some (unreadOf y e)) :: ·)
    else none
  | .assign (.var y) e =>
    if copiesFrom prog env e && !(env.lookup y).any (bitCopied prog) && !copiesItself prog env y e &&
        !assignsSelf (.var y) e then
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
  repeat' split at h
  all_goals first
    | (obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
       simp [stripBlock, stripStmt, unmadeOf, unreadOf, stripExpr, stripBlock_withoutDrop hm])
    | cases h

end MojoGrimoire.Elab
