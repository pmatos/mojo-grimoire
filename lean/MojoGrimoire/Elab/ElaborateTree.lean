import MojoGrimoire.Elab.AlikeArms

/-!
Elaboration from summaries gives the same statements as elaboration that
computes the slots live before each loop with `liveStmt`. The summaries
find the same slots, perhaps in another order (`treeStmt_mem`), and
elaboration depends only on which slots are live
(`MojoGrimoire.Elab.ElaborateCongr`). So `elabBody`, which reads the
summaries and walks no loop body once for each loop around it (#811), gives
the body that `elabBlockLive` gives (`elabBody_live`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- *Theorem: a block finds what it assigns in one pass.* What `elabBlockTree` gives, when
asked, as what its block assigns on every path is `mustWriteBlock` (`mustStep_eq`). -/
theorem elabBlockTree_must (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    (elabBlockTree ctx b ts after).2.2.get = mustWriteBlock ctx.sl b ctx.mustWrite := by
  match b with
  | [] => simp only [elabBlockTree, mustWriteBlock]; rfl
  | s :: rest =>
    have step := mustStep_eq ctx.prog ctx.sl ctx.env s rest ctx.mustWrite
    simp only [elabBlockTree]
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    rw [hs] at step
    have ih := elabBlockTree_must { ctx with sl := sl', env := env', owned := ctx.ownedAfter s } rest ts.tail after
    show mustStep ctx.sl s rest (elabBlockTree { ctx with sl := sl', env := env', owned := ctx.ownedAfter s } rest ts.tail after).2.2.get
      ctx.mustWrite = _
    rw [ih]
    exact step
termination_by structural b

mutual
/-- Elaboration agrees for any ordering of the live slots at the ways out
and after the statement. -/
theorem elabStmtTree_exits (ctx : Ctx) (s : Stmt) (x : Exits) (he : SameExits ctx.sl x)
    {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).1
      (elabStmtLive (ctx.withExits x) s A').1 ∧
    (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).2 = (elabStmtLive (ctx.withExits x) s A').2 := by
  match s with
  | .ifElse c a b =>
    simp only [elabStmtTree, elabStmtLive, treeStmt, LiveTree.kids]
    refine elabIfWith_same ctx he c _ _ h (fun y z hyz B B' hB => ?_)
      (fun B B' hB => ?_)
      (fun y z hyz B B' hB => ?_) (fun B B' hB => ?_)
    · have := blockSum_exits ctx.prog (ctx.sl.yesArm c y) ctx.env a (he.yesArm c hyz) hB
      simp only [treeBlock_yesArm ctx.prog ctx.sl ctx.env c a y] at this
      have e : (ctx.withExits x).sl.yesArm c z = ({ctx.sl.yesArm c y with exits := ((ctx.withExits x).sl.yesArm c z).exits} : Slots) :=
        (congrArg Ctx.sl (withExits_yesArm ctx x c y z)).symm
      rw [e]
      exact this
    · have := blockSum_exits ctx.prog (ctx.sl.noArm c) ctx.env b (he.noArm c) hB
      have e : (ctx.withExits x).sl.noArm c = ({ctx.sl.noArm c with exits := x} : Slots) :=
        (congrArg Ctx.sl (withExits_noArm ctx x c)).symm
      rw [e]
      exact this
    · have := elabBlockTree_exits {ctx with sl := ctx.sl.yesArm c y} a _ (he.yesArm c hyz) hB
      simp only [treeBlock_yesArm ctx.prog ctx.sl ctx.env c a y] at this
      rw [show ({ctx.sl with exits := x} : Slots) = (ctx.withExits x).sl from rfl, withExits_yesArm] at this
      exact this
    · have := elabBlockTree_exits {ctx with sl := ctx.sl.noArm c} b x (he.noArm c) hB
      rw [withExits_noArm] at this
      exact this
  | .whileLoop c body =>
    let entry := ((treeStmt ctx.prog ctx.sl ctx.env (.whileLoop c body)).apply (exitSummaries ctx.sl)).toList A
    let old := liveStmt (ctx.withExits x).prog (ctx.withExits x).sl (ctx.withExits x).env (.whileLoop c body) A'
    have hentry : SameMembers entry old := fun d => by
      unfold entry
      rw [LiveSum.contains_toList, ← treeStmt_mem]
      exact liveStmt_exits _ _ _ _ he h d
    let head := diff entry (tempsIn c)
    let prev := diff old (tempsIn c)
    have hh := SameMembers.diff hentry (SameMembers.refl (tempsIn c))
    obtain ⟨hl, hl2⟩ := elabBlockTree_exits {ctx with sl := ctx.sl.atLoop A head}
      body ((ctx.withExits x).sl.atLoop A' prev).exits (he.atLoop h hh) hh
    rw [withExits_atLoop, treeBlock_atLoop] at hl hl2
    have expr := elabExpr_congr ctx false c
      (SameMembers.union (SameMembers.refl (locSlots ctx.prog ctx.sl ctx.env c)) (edgesLive_same ctx.sl hl h))
    simp only [elabStmtTree, elabStmtLive, elabLoopWith]
    have kids : (treeStmt ctx.prog ctx.sl ctx.env (.whileLoop c body)).kids.1 =
      treeBlock ctx.prog ctx.sl ctx.env body := by simp only [treeStmt, LiveTree.kids]
    rw [kids]
    simp only [head, prev, entry, old] at hl hl2 expr hentry hh
    simp only [withExits_sl, withExits_prog, withExits_env, elabExpr_exits, consumedIn_exits, moves_exits,
      locSlots_exits, edgesLive_exits] at hl hl2 expr hentry hh ⊢
    rw [hl2, expr]
    exact ⟨hentry, loop_out_congr _ _ _ _ _ (by same_members) (by same_members) (by same_members)⟩
  | .loopExit _ | .ret _ | .pass | .drop _ | .dropIfPresent _ | .decl .. | .refDecl .. | .assign ..
  | .expr _ | .discard _ | .print _ =>
    simp only [elabStmtTree]
    rw [simple_out_exits _ he _ (by trivial)]
    refine ⟨?_, simple_out_congr _ _ (by trivial) h⟩
    simp only [elabStmtLive]
    exact liveStmt_exits _ _ _ _ he h
termination_by structural s

/-- A block also preserves the two destination sets across declarations. -/
theorem elabBlockTree_exits (ctx : Ctx) (b : List Stmt) (x : Exits) (he : SameExits ctx.sl x)
    {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).1
      (elabBlockLive (ctx.withExits x) b A').1 ∧
    (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).2.1 = (elabBlockLive (ctx.withExits x) b A').2 := by
  match b with
  | [] => simp only [elabBlockTree, elabBlockLive]; exact ⟨h, trivial⟩
  | s :: rest =>
    simp only [elabBlockTree, elabBlockLive, treeBlock, withExits_sl, withExits_prog, withExits_env, scopeAfter_exits]
    have hsx := scopeAfter_keeps_exits ctx.sl ctx.prog ctx.env s
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    rw [hs] at hsx
    have he' : SameExits sl' x := by unfold SameExits; rw [show sl'.exits = _ from hsx]; exact he
    simp only [List.tail_cons, List.headD_cons]
    obtain ⟨ht, ht2⟩ := elabBlockTree_exits { ctx with sl := sl', env := env', owned := ctx.ownedAfter s } rest x he' h
    rw [elabBlockTree_must, mustWriteBlock_exits sl' x]
    obtain ⟨hs1, hs2⟩ := elabStmtTree_exits { ctx with mustWrite := mustWriteBlock sl' rest ctx.mustWrite } s x he ht
    refine ⟨hs1, ?_⟩
    rw [hs2, ht2]
    rfl
termination_by structural b
end

/-- The explicit statement and the live slots agree for every statement. -/
theorem elabStmtTree_live (ctx : Ctx) (s : Stmt) {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).1 (elabStmtLive ctx s A').1 ∧
      (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).2 = (elabStmtLive ctx s A').2 :=
  elabStmtTree_exits ctx s ctx.sl.exits (fun _ => SameMembers.refl _) h

/-- The explicit block and the live slots agree for every block. -/
theorem elabBlockTree_live (ctx : Ctx) (b : List Stmt) {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).1 (elabBlockLive ctx b A').1 ∧
      (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).2.1 = (elabBlockLive ctx b A').2 :=
  elabBlockTree_exits ctx b ctx.sl.exits (fun _ => SameMembers.refl _) h

/-- A body elaborated from its summaries is the body that `elabBlockLive` elaborates, the
elaboration that walks each loop's body to find the slots live before it. -/
theorem elabBody_live (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    elabBody prog sl env params body entry =
      let declared := union params (declaredBlock body).reverse
      let owned := declared.flatMap fun p => p :: sl.partsIn p
      let orphans := sl.parts.filter fun q =>
        !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
      let owned := sl.result ++ orphans ++ owned
      let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
      let block := elabBlockLive ⟨prog, sl, owned, env, paramsAndParts, false, [], false, declaredAgain body, false⟩ body sl.kept
      drops owned (diff (params ++ entry) block.1) ++ block.2 := by
  simp only [elabBody]
  have h := fun ctx => elabBlockTree_live (A := sl.kept) (A' := sl.kept) ctx body (SameMembers.refl _)
  rw [SameMembers.diff_right _ (h _).1, (h _).2]

end MojoGrimoire.Elab
