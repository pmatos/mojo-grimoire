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
That move is made only when nothing names the variable again, neither to read it nor to
assign it, and when it may run code of the program (`moveRuns`): it is then the last thing that
happens to the value before it dies (`shiftedDrop`).
An assignment of `T(copy=x)` that nothing uses is no move of `x` either (#1891).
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
  | .method _ m args => !methodRaises prog m args
  | .callValue t@(.fn ..) _ _ => !t.callRaises
  | .copy _ | .listInit _ [_] => true
  | _ => false

/-- The statements `rest` without the destruction of the variable or field `y`,
if it is among the destructions that they start with. One that checks whether
`y` still has a value, since an error may have left it none, counts too. -/
def withoutDrop (y : Place) : List Stmt → Option (List Stmt)
  | .drop p :: rest => if p == y then some rest else (withoutDrop y rest).map (.drop p :: ·)
  | .dropIfPresent p :: rest => if p == y then some rest else (withoutDrop y rest).map (.dropIfPresent p :: ·)
  | _ => none

/-- Whether `e` is a call that may raise itself and gives a value. -/
def raisesResult (prog : Program) : Expr → Bool
  | .withDrops e .. => raisesResult prog e
  | .call f _ => callRaises prog f && f != caughtCall
  | .method _ "$takeFirst" _ => false
  | .method _ m args => methodRaises prog m args
  | .callValue (.fn _ _ effect) _ _ => effect == .mayRaise
  | _ => false

mutual
/-- Whether the statement `s` assigns the variable `x`. -/
def fillsStmt (x : Name) : Stmt → Bool
  | .assign (.var y) _ => x == y
  | .ifElse _ a b => fillsBlock x a || fillsBlock x b
  | .whileLoop _ body => fillsBlock x body
  | _ => false

/-- Whether a statement of the block `b` assigns the variable `x`. -/
def fillsBlock (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => fillsStmt x s || fillsBlock x rest
end

/-- What the name starts with of the variable that takes a value which dies at once (`shiftedDrop`). -/
def shiftedMark : String := "%moved."

/-- The variable of the program whose value dies at `p`. -/
def unshifted (p : Place) : Place := match p with
  | .var x => .var ((x.dropPrefix? shiftedMark).elim x (·.toString))
  | p => p

/-- Whether a move of a value of the type `t` may run code of the program. -/
def moveRuns (prog : Program) (t : Ty) : Bool :=
  hasMoveInit prog && match t with
    | .struct s => !(dataStruct prog s).any passedInRegisters
    | _ => false

/-- The statements `rest`, which start with destructions, with the value of the variable `y`, of the
type `t`, moved once more where it dies. -/
def shiftedDrop (y : Name) (t : Ty) : List Stmt → Option (List Stmt)
  | .drop p :: rest => if p == .var y then
      let moved := shiftedMark ++ y
      some (.decl moved t (some (.transfer (.var y))) :: .drop (.var moved) :: rest)
    else (shiftedDrop y t rest).map (.drop p :: ·)
  | _ => none

/-- `shiftedDrop` where only the way out of a raising call needs the values that die before that of `y`. -/
def shiftedPast (y : Name) (t : Ty) : List Stmt → Option (List Stmt)
  | .dropIfPresent p :: rest => ((shiftedPast y t rest).orElse fun _ => shiftedDrop y t rest).map (.dropIfPresent p :: ·)
  | _ => none

/-- The expression `e` without the destructions around it, and these. -/
def callParts : Expr → Expr × List Place × List Place × List Place
  | .withDrops e pre early post => (e, pre, early, post)
  | e => (e, [], [], [])

/-- Whether the call `e` returns a value, not a reference. -/
def givesValue (prog : Program) (env : TyEnv) : Expr → Bool
  | .call f _ => (callSig prog f).toOption.any (·.origin.isNone)
  | .method p m es => (methodSigOn prog env p m es.length).any (·.origin.isNone)
  | _ => false

/-- The call `e` of an expression statement, which may raise and gives a value that nothing
keeps, before the statements `rest`: the variables that die right after it die before that value,
so they become its own to end. `none` when no variable does, or when `e` returns a reference. -/
def endsBefore (prog : Program) (env : TyEnv) (e : Expr) (rest : List Stmt) : Option (List Stmt) :=
  let ds := rest.takeWhile (· matches .drop _)
  let (call, pre, early, post) := callParts e
  if ds.isEmpty || !givesValue prog env call || !raisesResult prog call then none else
    some (.expr (.withDrops call pre early (post ++ ds.filterMap fun | .drop p => some p | _ => none)) ::
      rest.dropWhile (· matches .drop _))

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
value of a type parameter is made too (`copiedAt`). `y = y`
copies nothing (`assignsSelf`), but for a value of a type parameter, which is copied, dies
and is stored. -/
def unmadeCopy (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : Option (List Stmt) :=
  match s with
  | .decl y t (some e) =>
    if copiesFrom prog env e && !isTempName y && !copiedAt prog ((y, t) :: env) (.var y) then
      (withoutDrop (.var y) rest).map (.decl y t (some (unmadeOf (.var y) e)) :: ·)
    else if buildsResult prog e && !copiesFrom prog env e && !isTempName y then
      (withoutDrop (.var y) rest).map (.decl y t (some (unreadOf (.var y) e)) :: ·)
    else if moveRuns prog t && raisesResult prog e && !copiesFrom prog env e && !isTempName y && !fillsBlock y rest then
      -- The call builds the value in `y`, and it moves once those that only the handler needed are gone.
      if let some moved := if e.isMovedIn then shiftedPast y t rest else none then some (.decl y t (some (.withDrops e [] [] [])) :: moved)
      else (shiftedDrop y t rest).map (.decl y t (some e) :: ·)
    else none
  | .assign p e =>
    if p matches .var _ && prog.copied.any (fun (f, q) => !isLentKey f && q == p) && e == .place p then
      some (.assign p (.withDrops e [] [] [p]) :: rest)
    else if p.isPath && copiesFrom prog env e && !copiedAt prog env p &&
        !copiesItself prog env (rootOf p) e && !assignsSelf p e && !outlivesCopy p e then
      (withoutDrop p rest).map (.assign p (unmadeOf p e) :: ·)
    else if p.isPath && e.copied?.isSome && !assignsSelf p e then
      (withoutDrop p rest).map (.assign p (unreadOf p e) :: ·)
    else none
  | .expr e => endsBefore prog env e rest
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

/-- One more move before a destruction erases to nothing, as the destruction does. -/
theorem stripBlock_shiftedDrop {y : Name} {t : Ty} {rest rest' : List Stmt} (h : shiftedDrop y t rest = some rest') :
    stripBlock rest' = stripBlock rest := by
  induction rest generalizing rest' with
  | nil => cases h
  | cons s rest ih =>
    unfold shiftedDrop at h
    split at h
    · rename_i p tail eq
      cases eq
      split at h
      · cases h
        simp [stripBlock, stripStmt, isTempName, shiftedMark]
      · obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [stripBlock, ih hm]
    · cases h

/-- So it does past the destructions of what only a way out needs. -/
theorem stripBlock_shiftedPast {y : Name} {t : Ty} {rest rest' : List Stmt} (h : shiftedPast y t rest = some rest') :
    stripBlock rest' = stripBlock rest := by
  induction rest generalizing rest' with
  | nil => cases h
  | cons s rest ih =>
    unfold shiftedPast at h
    split at h
    · rename_i p tail eq
      cases eq
      obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      cases inner : shiftedPast y t rest with
      | some r => simp only [inner, Option.orElse] at hm; cases hm; simp [stripBlock, stripStmt, ih inner]
      | none => simp only [inner, Option.orElse] at hm; simp [stripBlock, stripStmt, stripBlock_shiftedDrop hm]
    · cases h

/-- The destructions at the start of a block erase to nothing. -/
theorem stripBlock_dropWhile (rest : List Stmt) :
    stripBlock (rest.dropWhile (· matches .drop _)) = stripBlock rest := by
  induction rest with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp_all [List.dropWhile, stripBlock, stripStmt]

/-- So does giving them to the call before them. -/
theorem stripBlock_endsBefore {prog : Program} {env : TyEnv} {e : Expr} {rest out : List Stmt}
    (h : endsBefore prog env e rest = some out) : stripBlock out = stripStmt (.expr e) ++ stripBlock rest := by
  unfold endsBefore at h
  have parts : stripExpr (callParts e).1 = stripExpr e := by cases e <;> rfl
  simp only at h
  split at h
  · cases h
  · cases h
    simp [stripBlock, stripStmt, stripExpr, parts, stripBlock_dropWhile]

/-- A copy that is not made erases to the copy. -/
theorem stripBlock_unmadeCopy {prog : Program} {env : TyEnv} {s : Stmt} {rest out : List Stmt}
    (h : unmadeCopy prog env s rest = some out) : stripBlock out = stripStmt s ++ stripBlock rest := by
  unfold unmadeCopy at h
  repeat' split at h
  all_goals first
    | (rename_i hm
       cases h
       split at hm
       · simp [stripBlock, stripStmt, stripExpr, stripBlock_shiftedPast hm]
       · cases hm)
    | (cases h; simp [stripBlock, stripStmt, stripExpr])
    | exact stripBlock_endsBefore h
    | (obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp h
       first
        | simp [stripBlock, stripStmt, unmadeOf, unreadOf, stripExpr, stripBlock_withoutDrop hm]
        | simp [stripBlock, stripStmt, stripBlock_shiftedDrop hm])
    | cases h

end MojoGrimoire.Elab
