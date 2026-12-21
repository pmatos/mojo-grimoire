import MojoGrimoire.Elab.ElaborateTree
import MojoGrimoireTest.Elab.BodyLive

/-!
The elaboration of a body from the summaries of its liveness as it was
before #959, which finds what the rest of a block assigns on every path by
walking the rest again at each statement (`mustWriteBlock`), and the
theorem that `elabBody`, which finds it in one pass from the end of each
block (`mustStep`), gives the same statements. The definitions are
`elabStmtTree`, `elabBlockTree` and `elabBody` before #959, word for word
but their names, extended with the protected branches of #974.
-/

namespace MojoGrimoireTest.Elab.BodyMust

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

mutual
/-- Elaborates the statement `s` as `elabStmtLive` does, given the summaries
`t` of its liveness (`treeStmt`): a loop reads the slots live before it from
its summary instead of walking its body again, so no loop body is walked
once for each loop around it (#811). A statement without a block is
elaborated by `elabStmtLive`. -/
def elabStmtTreeWalk (ctx : Ctx) (s : Stmt) (t : LiveTree) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  match s with
  | .ifElse c a b =>
    let no := elabBlockTreeWalk { ctx with sl := sl.noArm c } b t.kids.2 after
    let yes := elabBlockTreeWalk { ctx with sl := sl.yesArm c (union no.1 after) } a t.kids.1 after
    let branches := union yes.1 no.1
    let c' := elabExpr ctx true c branches
    let held := heldBy sl (union (diff branches yes.1) (diff branches no.1)) []
    let avail := diff (diff (union c'.uses (union branches held)) (moves sl c))
      (c'.dropped ++ consumedIn ctx c)
    let live := union (uses sl c) branches
    (union live (heldBy sl (union (diff live yes.1) (diff live no.1)) []),
      if guardedHead c then
        let body := elabBlockTreeWalk { ctx with sl := sl.yesArm c (union no.1 after) } a t.kids.1
          (union no.1 after)
        let done := if c == .call "$try" [] then diff live after else []
        let early := if c == .call "$try" [] then tryEarly ctx.prog ctx.owned (diff no.1 after) body.2
          else (body.2.map (spareFor no.1), [])
        let onError := drops ctx.owned (diff (if c == .call "$try" [] then live else done) no.1) (fun _ => true)
        .ifElse c'.out early.1 (onError ++ no.2) :: drops ctx.owned (diff done early.2) (fun _ => true)
      else [.ifElse c'.out
      (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
      (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)])
  | .whileLoop c body =>
    let entry := t.sum.toList after
    let head := diff entry (tempsIn c)
    let loop := elabBlockTreeWalk { ctx with sl := sl.inLoop } body t.kids.1 head
    -- Read a returned Boolean reference before either loop edge releases its origins.
    let origins := locSlots ctx.prog sl ctx.env c
    let c' := elabExpr ctx false c (union origins (union loop.1 after))
    let gone := c'.dropped ++ consumedIn ctx c
    let avail := (diff (diff (union head origins) (moves sl c)) gone).filter (!underAny gone ·)
    (entry, .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
      drops ctx.owned (diff avail after) (fun _ => true))
  | s => elabStmtLive ctx s after

/-- Elaborates the block `b` as `elabBlockLive` does, given the summaries
`ts` of its statements (`treeBlock`). -/
def elabBlockTreeWalk (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockTreeWalk { ctx with sl, env } rest ts.tail after
    let must := mustWriteBlock sl rest ctx.mustWrite
    let here := elabStmtTreeWalk { ctx with mustWrite := must } s (ts.headD (.leaf LiveSum.id)) tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2)
end

/-- Elaborates a function body. `params` are the slots the function owns on
entry, in the order they die; those the body never uses before it defines
them are dropped before it runs. Each owned slot is followed by its
assigned parts, and a part of a parameter the function does not own, such
as `self` in an initializer, is owned for its own destruction alone and
dies first. Those parts and the assigned parts of the parameters die with
the parameters, before a call's temporaries (#453). The slots the caller
reads (`Slots.kept`) are live once it ends; the locals die after them,
the last declared first. The assigned
parts `entry` of the parameters that hold a value on entry die before the
body runs when it replaces them before any use (#396). The block is
elaborated from the summaries of its liveness (`elabBlockTreeWalk`), which
gives what `elabBlockLive` gives (`elabBlockTreeWalk_live`), unless it holds
a `break` or a `continue`, when it is elaborated by `elabBlockLive`. -/
def elabBodyWalk (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsIn p
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
  let ctx : Ctx := ⟨prog, sl, owned, env, paramsAndParts, false, [], false⟩
  let block := if blockAnyExit body then elabBlockLive ctx body sl.kept
    else elabBlockTreeWalk ctx body (treeBlock prog sl env body) sl.kept
  drops owned (diff (params ++ entry) block.1) ++ block.2

mutual
/-- The elaboration before #959 gives the statements that `elabStmtLive` gives. -/
theorem elabStmtTreeWalk_live (ctx : Ctx) (s : Stmt) (hs : Stmt.anyExit s = false) {A A' : List Place}
    (h : SameMembers A A') :
    SameMembers (elabStmtTreeWalk ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).1 (elabStmtLive ctx s A').1 ∧
      (elabStmtTreeWalk ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).2 = (elabStmtLive ctx s A').2 := by
  match s with
  | .ifElse c a b =>
    simp only [Stmt.anyExit, Bool.or_eq_false_iff] at hs
    obtain ⟨hn, hn2⟩ := elabBlockTreeWalk_live {ctx with sl := ctx.sl.noArm c} b hs.2 h
    have hd := SameMembers.union hn h
    have hY : SameMembers _ _ := fun d => ((elabBlockTreeWalk_live {ctx with sl := ctx.sl.yesArm c _} a
      hs.1 h).1 d).trans ((elabBlockLive_yesArm ctx c a hd (SameMembers.refl A')).1 d)
    have hy2 := (elabBlockTreeWalk_live {ctx with sl := ctx.sl.yesArm c _} a hs.1 h).2.trans
      (elabBlockLive_yesArm ctx c a hd (SameMembers.refl A')).2
    have hg2 := (elabBlockTreeWalk_live {ctx with sl := ctx.sl.yesArm c _} a hs.1 hd).2.trans
      (elabBlockLive_yesArm ctx c a hd (SameMembers.refl _)).2
    have hb := SameMembers.union hY hn
    simp only [treeBlock_yesArm ctx.prog ctx.sl ctx.env c a _ []] at hY hy2 hg2 hb
    simp only [elabStmtTreeWalk, elabStmtLive, elabIfWith, treeStmt,
      LiveTree.kids] at hn hn2 hY hy2 hg2 hb ⊢
    rw [hy2, hn2, elabExpr_congr ctx true c hb]
    refine ⟨?_, ?_⟩
    · same_members
    · split
      · rw [hg2, tryEarly_congr ctx.prog ctx.owned (SameMembers.diff hn h), spareFor_congr hn]
        split <;> congr 1
        all_goals
          first | apply drops_congr | congr 2 <;> apply drops_congr
          all_goals same_members
          all_goals exact fun _ => rfl
      · congr 3 <;> apply drops_congr <;> same_members
  | .whileLoop c body =>
    have he : SameMembers ((treeStmt ctx.prog ctx.sl ctx.env (.whileLoop c body)).sum.toList A)
        (liveStmt ctx.prog ctx.sl ctx.env (.whileLoop c body) A') := fun d => by
      rw [LiveSum.contains_toList, ← treeLoop_mem _ _ _ _ _]; exact liveStmt_congr _ _ _ _ h d
    simp only [Stmt.anyExit] at hs
    obtain ⟨hl, hl2⟩ := elabBlockTreeWalk_live {ctx with sl := ctx.sl.inLoop} body hs
      (SameMembers.diff he (SameMembers.refl (tempsIn c)))
    simp only [treeStmt, LiveTree.sum, Thunk.get] at he hl hl2
    simp only [elabStmtTreeWalk, elabStmtLive, elabLoopWith, treeStmt, LiveTree.sum, Thunk.get, LiveTree.kids,
      Slots.atLoop_quiet _ (blockOwnExits_of_anyExit body hs)]
    rw [hl2, elabExpr_congr ctx false c (SameMembers.union (SameMembers.refl _) (SameMembers.union hl h))]
    exact ⟨he, loop_out_congr _ _ _ (by same_members) (by same_members)⟩
  | .loopExit _ => simp [Stmt.anyExit] at hs
  | .ret _ | .pass | .drop _ | .dropIfPresent _ =>
    simp only [elabStmtTreeWalk, elabStmtLive]
    exact ⟨liveStmt_congr _ _ _ _ h, trivial⟩
  | .decl x t init =>
    simp only [elabStmtTreeWalk, elabStmtLive]
    cases init <;> simp only [Option.map_none, Option.map_some] <;> (try rw [elabExpr_congr _ _ _ h]) <;>
      rw [dying_congr _ _ _ h, retained_congr _ _ h] <;> exact ⟨liveStmt_congr _ _ _ _ h, by first | trivial | rfl⟩
  | .refDecl x e =>
    simp only [elabStmtTreeWalk, elabStmtLive]
    rw [elabExpr_congr ctx true e h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ h, rfl⟩
  | .assign p e =>
    simp only [elabStmtTreeWalk, elabStmtLive]
    rw [elabAssign_congr ctx p e h]
    exact ⟨liveStmt_congr _ _ _ _ h, rfl⟩
  | .expr e =>
    simp only [elabStmtTreeWalk, elabStmtLive]
    rw [elabExpr_congr ctx true e h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ h, rfl⟩
  | .discard e =>
    simp only [elabStmtTreeWalk, elabStmtLive]
    rw [elabExpr_congr ctx false e h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ h, rfl⟩
  | .print args =>
    simp only [elabStmtTreeWalk, elabStmtLive]
    rw [elabPrintArgs_congr ctx args h, dying_congr _ _ _ h, retained_congr _ _ h]
    exact ⟨liveStmt_congr _ _ _ _ h, rfl⟩
termination_by structural s

/-- The elaboration of a block before #959 gives the statements that `elabBlockLive` gives. -/
theorem elabBlockTreeWalk_live (ctx : Ctx) (b : List Stmt) (hb : blockAnyExit b = false) {A A' : List Place}
    (h : SameMembers A A') :
    SameMembers (elabBlockTreeWalk ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).1 (elabBlockLive ctx b A').1 ∧
      (elabBlockTreeWalk ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).2 = (elabBlockLive ctx b A').2 := by
  match b with
  | [] => simp only [elabBlockTreeWalk, elabBlockLive]; exact ⟨h, trivial⟩
  | s :: rest =>
    simp only [blockAnyExit, Bool.or_eq_false_iff] at hb
    simp only [elabBlockTreeWalk, elabBlockLive, treeBlock]
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    simp only [List.tail_cons, List.headD_cons]
    obtain ⟨ht, ht2⟩ := elabBlockTreeWalk_live { ctx with sl := sl', env := env' } rest hb.2 h
    obtain ⟨hs1, hs2⟩ := elabStmtTreeWalk_live { ctx with mustWrite := mustWriteBlock sl' rest ctx.mustWrite } s hb.1 ht
    exact ⟨hs1, by rw [hs2, ht2]⟩
termination_by structural b
end

/-- `elabBody` gives the statements that it gave before #959. -/
theorem elabBody_eq_walk (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    elabBody prog sl env params body entry = elabBodyWalk prog sl env params body entry := by
  rw [BodyLive.elabBody_eq_live]
  simp only [BodyLive.elabBodyLive, elabBodyWalk]
  split
  · rfl
  · next hb =>
    have h := fun ctx => elabBlockTreeWalk_live (A := sl.kept) (A' := sl.kept) ctx body (by simpa using hb)
      (SameMembers.refl _)
    rw [SameMembers.diff_right _ (h _).1, (h _).2]

end MojoGrimoireTest.Elab.BodyMust
