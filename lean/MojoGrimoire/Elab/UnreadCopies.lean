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
before the value of an assignment, and before one that some path still uses. An
assignment of `T(copy=x)` that nothing uses is no move of `x` either (#1891).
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

/-- The statements `rest` without the destruction of the variable or field `y`,
if it is among the destructions that they start with. One that checks whether
`y` still has a value, since an error may have left it none, counts too. -/
def withoutDrop (y : Place) : List Stmt → Option (List Stmt)
  | .drop p :: rest => if p == y then some rest else (withoutDrop y rest).map (.drop p :: ·)
  | .dropIfPresent p :: rest => if p == y then some rest else (withoutDrop y rest).map (.dropIfPresent p :: ·)
  | _ => none

/-- Whether `e` copies through a pointer that may point to the variable `y`
itself: that copy is made all the same (#1822). -/
def copiesItself (prog : Program) (env : TyEnv) (y : Name) : Expr → Bool
  | .withDrops e _ _ _ => copiesItself prog env y e
  | .method p m _ => pointeeMethod m && ((placeTyOf prog env p).filter isPointer).any fun t =>
      (originParts t).any (·.root == y)
  | _ => false

/-- Whether the old value of `p` dies between the copy `e` and the store: a
reference that `e` reads may point to it, so the copy is made all the same. -/
def outlivesCopy (p : Place) : Expr → Bool
  | .withDrops (.withDrops _ [] [] []) dying [] [] => dying.contains p
  | _ => false

/-- The statement `s`, before the statements `rest` of its block, when it
copies a value into a variable that dies at once: the copy is not made
(`unmadeOf`), or when a call builds the value there (`unreadOf`). A bit copy of
what a returned reference points to is made once the call is done, and a copy of a
value of a type parameter is made too (`ofTypeParameter`). `y = y`
copies nothing (`assignsSelf`). -/
def unmadeCopy (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : Option (List Stmt) :=
  match s with
  | .decl y t (some e) =>
    if copiesFrom prog env e && !isTempName y && !bitCopied prog t && !ofTypeParameter env t then
      (withoutDrop (.var y) rest).map (.decl y t (some (unmadeOf (.var y) e)) :: ·)
    else if buildsResult prog e && !copiesFrom prog env e && !isTempName y then
      (withoutDrop (.var y) rest).map (.decl y t (some (unreadOf (.var y) e)) :: ·)
    else none
  | .assign p e =>
    if p.isPath && copiesFrom prog env e && !(placeTyOf prog env p).any (fun t => bitCopied prog t || ofTypeParameter env t) &&
        !copiesItself prog env (rootOf p) e && !assignsSelf p e && !outlivesCopy p e then
      (withoutDrop p rest).map (.assign p (unmadeOf p e) :: ·)
    else if p.isPath && e.copied?.isSome && !assignsSelf p e then
      (withoutDrop p rest).map (.assign p (unreadOf p e) :: ·)
    else none
  | _ => none

/-- Leaving out a destruction leaves what erasing them all leaves. -/
theorem stripBlock_withoutDrop {y : Place} {rest rest' : List Stmt} (h : withoutDrop y rest = some rest') :
    stripBlock rest' = stripBlock rest := by
  induction rest generalizing rest' with
  | nil => cases h
  | cons s rest ih =>
    unfold withoutDrop at h
    split at h
    iterate 2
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
