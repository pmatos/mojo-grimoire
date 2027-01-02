import MojoGrimoire.Check.Quick.BatchPass
import MojoGrimoire.Check.Quick.ReadBinding
import MojoGrimoire.Check.Quick.WrittenOrigins

/-!
Checking a tree of calls (#305). Prepare the locations of each call
from the probes of its arguments, sharing their places in batches.
A single name table serves the tree, with a fresh search on a scope
change. The argument order, checks and state updates are the same as
for an unprepared call, as the equalities for each step show. The
compiler simplification at the end uses the prepared checks for calls.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

structure Node (ns : Names) (prog : Program) (e : Expr) where
  loc : Bool → CheckM (LocatedBatch ns)
  run : Bool → Bool → Option Place → Bool → (Signature → Signature) → CheckM Ty
  loc_eq : ∀ b, project expand (loc b) = locOfAs prog b e passedMutable
  run_eq : ∀ r l t sc proj, run r l t sc proj = checkExprAs prog r e l t sc proj

abbrev Marks := List (List Place × Nat)

def argMisfit (prog : Program) (fit : Fit) (f : Name) (a : Expr) (p : Param) : CheckM Unit := do
  unless a matches .withDrops .. do discard (checkArg prog fit f p .call a)

theorem map_argMisfit (prog : Program) (fit : Fit) (f : Name) (args : List Expr) :
    (args.attach.map fun ⟨a, _⟩ p => do
      unless a matches .withDrops .. do discard (checkArg prog fit f p .call a)) =
      args.map (argMisfit prog fit f) := by
  conv => rhs; rw [← List.attach_map_subtype_val args, List.map_map]
  apply List.map_congr_left
  rintro ⟨a, _⟩ _
  cases a <;> rfl

structure Args (ns : Names) (prog : Program) (es : List Expr) where
  origins : Bool → List OriginPart → List Param → CheckM (LocatedBatch ns)
  changed : List Param → CheckM (List Place)
  locs : List Param → CheckM (List PassedLoc)
  run : Fit → Name → List Param → Nat → Nat → CheckM (Stamps ns)
  misfits : Fit → Name → List (Param → CheckM Unit)
  origins_eq : ∀ b os ps, project expand (origins b os ps) = originsOf prog b os ps es passedMutable
  changed_eq : ∀ ps, changed ps = changedArgs prog ps es
  locs_eq : ∀ ps, locs ps = locationArgs prog ps es
  run_eq : ∀ fit f ps n m, project unpackAll (run fit f ps n m) = checkArgs prog fit f .call ps es n m
  misfits_eq : ∀ fit f, misfits fit f = es.map (argMisfit prog fit f)

variable {ns : Names} {prog : Program} {e : Expr} {args : List Expr}

def Node.probeLoc (p : Node ns prog e) : CheckM (LocatedBatch ns) := do
  p.loc (← get).strictOrigins

theorem Node.normal (p : Node ns prog e) : project expand p.probeLoc = locOf prog e := by
  simp only [probeLoc, project_bind, p.loc_eq, locOf]

def Node.pass (p : Node ns prog e) (fit : Fit) (f : Name) (prm : Param) (load : ArgLoad)
    (rest : Option (CheckError → CheckM Unit)) : CheckM (Stamp ns) :=
  match (generalizing := false) e with
  | .call _ _ | .unary .. | .binary .. => do
    let typing := discard (typeArg prog e)
    let check := fun r => ownValue prog (isElement f load rest) e r (p.run r true none (load.borrowedBy prm) id)
    if prm.conv == .out then
      deferMatch? rest typing (throw (CheckError.invalidConvention f))
    let check := fun r => lateArg prog rest typing f e fit prm (check (r || isCopyMaker f))
    let built := argTurn prog f (some prm) e == .built
    passLocated prog e (argTurn prog f (some prm) e == .late)
      (if passedByValue prog prm then pure none else p.probeLoc) (fun os mq => do
      let t ← check true
      if prm.conv == .mutable && (!mq || isView prm.ty) && !(storedGetter prog e && argTurn prog f (some prm) e == .late) then
        deferMatch? rest (pure ()) (throw (fit.misfit (CheckError.immutablePlace (os.get.headD (.var f)))))
      deferMatch? rest (pure ())
        (if prm.conv matches .mutable | .ref then expectBound prog fit prm.ty t else expectArg fit prm.ty t)) (do
      if prm.conv == .mutable then
        unless built do
          if let some m ← lateMutArg prog fit prm.ty e (check true) rest then return m
        deferMatch? rest typing (throw (if built then fit.misfit (temporaryPassedMut f)
          else notPlaceError prog fit f e))
      valueArg prog (isCopyMaker f) rest e fit prm.ty check (returnsRef prog e)
      let k ← mark
      pure (← if built then pure [] else readLate ns prog e, k))
  | _ => project (stamp ns) (checkLeaf ns prog fit f prm load (argChecked load e) rest)

theorem Node.pass_eq (p : Node ns prog e) (fit : Fit) (f : Name) (prm : Param) (load : ArgLoad)
    (rest : Option (CheckError → CheckM Unit)) :
    project unpack (p.pass fit f prm load rest) = checkArg prog fit f prm load (argChecked load e) rest := by
  cases e with
  | call | unary | binary =>
    rw [argChecked_other (by simp)]
    simp only [pass, project_if, project_bind, passLocated_eq, project_pure,
      expand, p.normal, p.run_eq, checkArg, passExprArg, passedArg, elemArg, ite_self,
      bind_assoc, Thunk.get, branch_bind, readLate_eq]
    rfl
  | _ => simp only [pass, checkLeaf_eq]; exact project_id _ _ (unpack_stamp ns) _

def Node.cons (p : Node ns prog e) (tail : Args ns prog args) : Args ns prog (e :: args) :=
  { origins := fun b os ps => match ps with
      | [] => pure (some (batch ns [], !readsUntracked (originRoots os)))
      | prm :: prms => prepend prog e b os prm (p.loc b) (tail.origins b os prms)
    changed := fun ps => match ps with
      | [] => pure []
      | prm :: prms => do
        let rest ← tail.changed prms
        match prm.conv, e with
        | .mutable, .place q => pure (q :: rest)
        | .mutable, _ => pure ((← originPlaces prog e) ++ rest)
        | _, _ => pure rest
    locs := fun ps => match ps with
      | [] => pure []
      | prm :: prms => do
        let rest := (← pointerLocs prog prm e) ++ (← tail.locs prms)
        if let .transfer q := e then
          let c := if prm.conv == .owned || prm.conv == .deinit then .mutable else prm.conv
          return (← passedPlace prog c q) :: rest
        if passedByValue prog prm && !takesView prm && !(prm.conv == .read && standsForPack prm.name) then return rest
        if let .place q := e then
          if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog q) then return rest
          let found ← if takesView prm then (do pure ((← heldLoc prog q) <|> (← project expand p.probeLoc))) else pure none
          return (← passedPlace prog prm.conv q).asView prm (← get).vars found :: rest
        if let .withDrops (.place q) _ _ _ := e then
          if ← intElemBool prog q then return rest
        let found ← project expand p.probeLoc
        let some (o :: os, _) := found | return rest
        let shapes ← (o :: os).mapM (placeShape prog)
        pure (PassedLoc.asView { conv := prm.conv, place := o, places := o :: os, shapes } prm (← get).vars found :: rest)
    run := fun fit f ps n m => match ps with
      | [] => throw (fit.misfit (CheckError.arityMismatch f n m))
      | prm :: prms => do
        let next := tail.run fit f prms n m
        let obtained := argLoadOf .call f args e
        runCons prog e obtained
          (p.pass fit f prm obtained (argRest .call (misfitRest (ownArgs prog args) next))) next
    misfits := fun fit f => (match (generalizing := false) e with
      | .withDrops .. => fun _ => pure ()
      | _ => fun prm => discard (project unpack (p.pass fit f prm .call none))) :: tail.misfits fit f
    origins_eq := by
      intro b os ps
      cases ps with
      | nil => simp only [originsOf, project_pure, expand, list_batch]
      | cons prm prms => exact prepend_eq _ _ _ _ _ _ _ _ _ (p.loc_eq b) (tail.origins_eq b os prms)
    changed_eq := by
      intro ps
      cases ps with
      | nil => simp only [changedArgs]
      | cons prm prms =>
        simp only [changedArgs,tail.changed_eq]
        congr 1
        funext rest
        cases prm.conv <;> cases e <;> rfl
    locs_eq := by
      intro ps
      cases ps <;> simp only [locationArgs,tail.locs_eq,p.normal] <;> rfl
    run_eq := by
      intro fit f ps n m
      cases ps with
      | nil => simp only [checkArgs]; rfl
      | cons prm prms =>
        simp only [checkArgs, runCons_eq, elementArg, ← tail.run_eq, misfit_project, p.pass_eq]
    misfits_eq := by
      intro fit f
      simp only [tail.misfits_eq, p.pass_eq, List.map_cons]
      cases e <;> rfl }


def Args.finish (a : Args ns prog args) (asRef late : Bool) (callee : Name) (sig : Signature)
    (marks : Stamps ns) : CheckM Ty :=
  finishBatch prog asRef late callee sig args marks (a.changed sig.params)

theorem Args.finish_eq (a : Args ns prog args) (r l : Bool) (f : Name) (sig : Signature) (ks : Stamps ns) :
    a.finish r l f sig ks = finishCall prog r l f sig args (unpackAll ks) := by
  simp only [finish, finishBatch_eq, a.changed_eq, finishCall]

def Args.call (a : Args ns prog args) (f : Name) (r l : Bool) (target : Option Place) (sc : Bool)
    (project : Signature → Signature) : CheckM Ty :=
  match callSig prog f with
  | .error _ => checkExprAs prog r (.call f args) l target sc project
  | .ok declared => do
    let first ← if let .place p :: rest := args then do
        resolve ns prog f (typePlace prog p)
        typeFirst prog f p (typePlace prog p) (rest.attach.map fun ⟨e, _⟩ => (e, typeArg prog e))
      else do resolve ns prog f; pure id
    requireInPlace f args
    rejectHidden ns prog f (typeArgs prog args)
    let sig ← literalResult prog f declared args
    first <| invoke prog f sig args.length (ownArgs prog args)
      (conflicts ns (calleeName f) sig.params args (sharedLocs prog f declared none args) (a.locs sig.params))
      (fun fit => do
        misfitsInTurn f sig.params (a.misfits fit f)
        a.run fit f sig.params sig.params.length args.length)
      (fun ks => a.finish r l f (project sig) ks)

theorem Args.call_eq (a : Args ns prog args) (f : Name) (r l : Bool) (t : Option Place) (sc : Bool)
    (project : Signature → Signature) :
    a.call f r l t sc project = checkExprAs prog r (.call f args) l t sc project := by
  unfold call
  split
  · rfl
  · next sig h =>
    unfold checkExprAs
    simp only [resolve_eq, rejectHidden_eq, a.locs_eq, a.misfits_eq, ← map_argMisfit, a.finish_eq,
      invoke_eq, project_bind, a.run_eq, h]
    rfl

def Args.loc (a : Args ns prog args) (f : Name) (b : Bool) : CheckM (LocatedBatch ns) :=
  called ns prog f (a.origins b)

theorem Args.loc_eq (a : Args ns prog args) (f : Name) (b : Bool) :
    project expand (a.loc f b) = locOfAs prog b (.call f args) passedMutable :=
  called_eq _ _ _ _ _ _ (a.origins_eq b)

def Args.node (s : State) (a : Args ns prog args) (f : Name) : Node ns prog (.call f args) :=
  { loc := (saved s (a.loc f)).read
    run := a.call f
    loc_eq := saved_eq _ _ _ _ (a.loc_eq f)
    run_eq := a.call_eq f }

def Node.unary {a : Expr} (op : UnOp) (arg : Node ns prog a) : Node ns prog (.unary op a) :=
  { loc := fun _ => pure none
    run := fun _ _ _ _ _ => withSlotted false do
      rejectMisfit (unaryOperandMisfit prog op a (← operandTy prog a)) do
        discard (typeArg prog a)
        literalArgs prog a true
      let ta ← arg.run (!op.isArithmetic) false none false id
      checkedUnaryTy prog op a ta
    loc_eq := by intros; simp [locOfAs, project_pure, expand]
    run_eq := by intros; unfold checkExprAs; simp only [arg.run_eq] }

def Node.binary {a b : Expr} (op : BinOp) (left : Node ns prog a) (right : Node ns prog b) :
    Node ns prog (.binary op a b) :=
  { loc := fun _ => pure none
    run := fun _ _ _ _ _ =>
      checkBinaryTemps prog (.binary op a b) fun delayed finish =>
        checkBinary prog op a b (typeArg prog a) (typeArg prog b)
          (left.run · delayed none false id) (right.run · delayed none false id)
          (literalArgs prog a)
          (literalArgs prog b · true)
          (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b) finish
    loc_eq := by intros; simp [locOfAs, project_pure, expand]
    run_eq := by intros; unfold checkExprAs; simp only [left.run_eq, right.run_eq] }

mutual
def prepareNamed (ns : Names) (prog : Program) (s : State) : (e : Expr) → Node ns prog e
  | .call f es => (prepareList ns prog s es).node s f
  | .unary op a => .unary op (prepareNamed ns prog s a)
  | .binary op a b => .binary op (prepareNamed ns prog s a) (prepareNamed ns prog s b)
  | e => ⟨fun b => leaf ns prog b e, fun r l t sc proj => checkExprAs prog r e l t sc proj,
      fun b => leaf_eq _ _ b e, fun _ _ _ _ _ => rfl⟩

def prepareList (ns : Names) (prog : Program) (s : State) : (es : List Expr) → Args ns prog es
  | [] => ⟨fun b os ps => project (pack ns) (originsOf prog b os ps [] passedMutable),
      fun ps => changedArgs prog ps [], fun ps => locationArgs prog ps [],
      fun fit f ps n m => project (List.map (stamp ns)) (checkArgs prog fit f .call ps [] n m),
      fun _ _ => [], fun _ _ _ => project_id _ _ (expand_pack ns) _,
      fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => project_id _ _
        (by intro ls; simp [unpackAll, List.map_map, Function.comp_def, unpack_stamp]) _,
      fun _ _ => rfl⟩
  | e :: es => (prepareNamed ns prog s e).cons (prepareList ns prog s es)
end

def prepare (prog : Program) (s : State) (e : Expr) := prepareNamed (.tree s.vars e) prog s e

def prepareArgs (prog : Program) (s : State) (es : List Expr) := prepareList (.of s.vars) prog s es

def prepared (p : Program) (r : Bool) (e : Expr) (l : Bool) (t : Option Place) (sc : Bool)
    (project : Signature → Signature) : CheckM Ty :=
  match e with
  | .call .. | .binary .. | .unary .. => fun s => (prepare p s e).run r l t sc project s
  | _ => checkExprAs p r e l t sc project

@[csimp] theorem checkExprAs_eq_prepared : @checkExprAs = prepared := by
  funext p r e l t sc project s
  cases e <;> try rfl
  all_goals simp only [prepared, Node.run_eq]

end MojoGrimoire.Check.Probe
