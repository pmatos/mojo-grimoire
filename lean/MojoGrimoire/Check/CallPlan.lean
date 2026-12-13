import MojoGrimoire.Check.LocationProbe

/-!
Checking a tree of calls (#305). Prepare the locations of each call
from the probes of its arguments. The ordinary and possible locations
differ on reference mutability and remain separate. The argument order,
checks and state updates are the same as for an unprepared call, as
the equalities for each step show. The compiler simplification at the
end uses the prepared checks for calls.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

structure Node (prog : Program) (e : Expr) where
  loc : Bool → Bool → CheckM Result
  run : Bool → Bool → Option Place → Bool → CheckM Ty
  loc_eq : ∀ sub b, loc sub b = locOfAs prog b e (mutable sub)
  run_eq : ∀ r l t sc, run r l t sc = checkExprAs prog r e l t sc

abbrev Marks := List (List Place × Nat)

structure Args (prog : Program) (es : List Expr) where
  origins : Bool → Bool → List Name → List Param → CheckM Result
  changed : List Param → CheckM (List Place)
  locs : List Param → CheckM (List PassedLoc)
  run : Fit → Name → List Param → Nat → Nat → CheckM Marks
  origins_eq : ∀ sub b os ps, origins sub b os ps = originsOf prog b os ps es (mutable sub)
  changed_eq : ∀ ps, changed ps = changedArgs prog ps es
  locs_eq : ∀ ps, locs ps = locationArgs prog ps es
  run_eq : ∀ fit f ps n m, run fit f ps n m = checkArgs prog fit f .call ps es n m

variable {prog : Program} {e : Expr} {args : List Expr}

def Node.probeLoc (p : Node prog e) (sub : Bool) : CheckM Result := do
  p.loc sub (← get).strictOrigins

theorem Node.normal (p : Node prog e) : p.probeLoc false = locOf prog e := by
  simp only [probeLoc, p.loc_eq, locOf]; rfl

theorem Node.possible (p : Node prog e) : p.probeLoc true = possibleLocation prog e := by
  simp only [probeLoc, p.loc_eq, possibleLocation]; rfl

def Node.pass (p : Node prog e) (fit : Fit) (f : Name) (prm : Param)
    (rest : Option (CheckError → CheckM Unit)) : CheckM (List Place × Nat) :=
  match (generalizing := false) e with
  | .call _ _ | .unary .. | .binary .. => do
    let typing := discard (typeArg prog e)
    let check := fun r => p.run r true none (ArgLoad.call.borrowedBy prm)
    if prm.conv == .out then
      deferMatch? rest typing (throw (CheckError.invalidConvention f))
    match ← if passedByValue prog prm then pure none else p.probeLoc false with
    | some (os, mq) =>
      let t ← check true
      if prm.conv == .mutable && !mq then
        deferMatch? rest (pure ()) (throw (fit.misfit (CheckError.immutablePlace (os.headD (.var f)))))
      deferMatch? rest (pure ()) (expectArg fit prm.ty t)
      pure (os, ← mark)
    | none =>
      if prm.conv == .mutable then
        deferMatch? rest typing (throw (notPlaceError prog fit f e))
      valueArg prog rest e fit prm.ty check (returnsRef prog e)
      let k ← mark
      pure (← lateLocs prog e, k)
  | _ => checkArg prog fit f prm .call (argChecked .call e) rest

theorem Node.pass_eq (p : Node prog e) (fit : Fit) (f : Name) (prm : Param)
    (rest : Option (CheckError → CheckM Unit)) :
    p.pass fit f prm rest = checkArg prog fit f prm .call (argChecked .call e) rest := by
  cases e <;> try rfl
  all_goals simp only [pass, p.normal, p.run_eq, argChecked, literalArg, checkArg, passExprArg]
  all_goals rfl

def Node.cons (p : Node prog e) (tail : Args prog args) : Args prog (e :: args) :=
  { origins := fun sub b os ps => match ps with
      | [] => pure (some ([], true))
      | prm :: prms => do
        let some (rest, m) ← tail.origins sub b os prms | pure none
        if os.contains prm.name && prm.conv == .owned then
          let vars := (← get).vars
          pure (some (match (generalizing := false) e with | .transfer q => resolvePlace vars q ++ rest | _ => rest, m))
        else if os.contains prm.name then
          if let some q := placeOf e then
            if ← intElemBool prog q then pure (some (rest, false))
            else
              let some (qs, mq) ← p.loc sub b | do pure (if b then none else some (rest, false))
              pure (some (qs ++ rest, m && passOn prm.conv mq))
          else
            let some (qs, mq) ← p.loc sub b | do pure (if b then none else some (rest, false))
            pure (some (qs ++ rest, m && passOn prm.conv mq))
        else pure (some (rest, m))
    changed := fun ps => match ps with
      | [] => pure []
      | prm :: prms => do
        let rest ← tail.changed prms
        match prm.conv, e with
        | .mutable, .place q => pure (q :: rest)
        | .ref, .place q => if ← subscriptsMutable q then pure (q :: rest) else pure rest
        | .mutable, a | .ref, a =>
          match ← p.probeLoc true with
          | some (os, m) => pure (if prm.conv == .mutable || m then os ++ rest else rest)
          | none => pure rest
        | _, _ => pure rest
    locs := fun ps => match ps with
      | [] => pure []
      | prm :: prms => do
        let rest ← tail.locs prms
        if let .transfer q := e then
          let c := if prm.conv == .owned then .mutable else prm.conv
          return (← passedPlace prog c q) :: rest
        if passedByValue prog prm then return rest
        if let .place q := e then
          if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog q) then return rest
          else return (← passedPlace prog prm.conv q) :: rest
        let some (o :: os, m) ← p.probeLoc true | return rest
        let shapes ← (o :: os).mapM (placeShape prog)
        pure ({ conv := prm.conv, place := o, places := o :: os, shapes,
                lent := lentMutably prm.conv (o :: os) m } :: rest)
    run := fun fit f ps n m => match ps with
      | [] => throw (fit.misfit (CheckError.arityMismatch f n m))
      | prm :: prms => do
        let next := tail.run fit f prms n m
        let l ← p.pass fit f prm (argRest .call (misfitRest (ownArgs prog args) next))
        pure (l :: (← next))
    origins_eq := by
      intro sub b os ps
      cases ps <;> simp only [originsOf,tail.origins_eq,p.loc_eq] <;> rfl
    changed_eq := by
      intro ps
      cases ps with
      | nil => simp only [changedArgs]
      | cons prm prms =>
        simp only [changedArgs,tail.changed_eq,p.possible]
        congr 1
        funext rest
        cases prm.conv <;> cases e <;> rfl
    locs_eq := by
      intro ps
      cases ps <;> simp only [locationArgs,tail.locs_eq,p.possible] <;> rfl
    run_eq := by
      intro fit f ps n m
      cases ps <;> simp only [checkArgs,tail.run_eq,p.pass_eq] <;> rfl }


def Args.finish (a : Args prog args) (asRef late : Bool) (callee : Name) (sig : Signature)
    (marks : Marks) : CheckM Ty := do
  recheckArgs prog args marks
  unless late && lateGetter prog callee do
    let _ ← finishGetterLoads prog args (callLoadOrder prog callee sig.params) .noneType
  args.forM (checkArgLiteralDrops prog)
  for q in consumedArgs sig.params args do markMoved prog q
  for q in ← a.changed sig.params do changePlace prog q
  recheckIntElemArgs prog sig.params args marks
  instCall prog callee
  refResult prog asRef sig args

theorem Args.finish_eq (a : Args prog args) (r l : Bool) (f : Name) (sig : Signature) (ks : Marks) :
    a.finish r l f sig ks = finishCall prog r l f sig args ks := by
  simp only [finish, a.changed_eq, finishCall]

def Args.call (a : Args prog args) (f : Name) (r l : Bool) (target : Option Place) (sc : Bool) :
    CheckM Ty :=
  match callSig prog f with
  | .error _ => checkExprAs prog r (.call f args) l target sc
  | .ok sig => do
    if let .place p :: rest := args then
      resolveCallee prog f (typePlace prog p)
      typeFirst prog f (typePlace prog p) (rest.attach.map fun ⟨e, _⟩ => (e, typeArg prog e))
    else resolveCallee prog f
    requireInPlace f args
    rejectCalledVar prog f (typeArgs prog args)
    let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call
    let locs ← a.locs sig.params
    let ks ← callOrder (ownArgs prog args)
      (lateResolution prog (← get).resolved f <|> arityMisfit fit f sig.params.length args.length) locs
      (a.run fit f sig.params sig.params.length args.length)
    a.finish r l f sig ks

theorem Args.call_eq (a : Args prog args) (f : Name) (r l : Bool) (t : Option Place) (sc : Bool) :
    a.call f r l t sc = checkExprAs prog r (.call f args) l t sc := by
  unfold call
  split
  · rfl
  · next sig h =>
    unfold checkExprAs
    simp only [a.locs_eq,a.run_eq,a.finish_eq,h]
    rfl

def Args.loc (a : Args prog args) (f : Name) (sub b : Bool) : CheckM Result := do
  if (← findVar f).isSome then pure (some ([], false)) else
  match callSig prog f with
  | .ok ⟨_,params,_,some os,_⟩ => a.origins sub b os params
  | _ => pure none

theorem Args.loc_eq (a : Args prog args) (f : Name) (sub : Bool) :
    a.loc f sub = fun b => locOfAs prog b (.call f args) (mutable sub) := by
  funext b
  simp only [loc, a.origins_eq, locOfAs]
  rfl

def Args.node (s : State) (a : Args prog args) (f : Name) : Node prog (.call f args) :=
  let actual := memo s (a.loc f false)
  let possible := memo s (a.loc f true)
  { loc := fun sub => if sub then possible.read else actual.read
    run := a.call f
    loc_eq := by
      intro sub b
      cases sub <;> simp only [Bool.false_eq_true, ite_false, ite_true, possible, actual, a.loc_eq, memo_loc]
    run_eq := a.call_eq f }

def Node.unary {a : Expr} (op : UnOp) (arg : Node prog a) : Node prog (.unary op a) :=
  { loc := fun _ _ => pure none
    run := fun _ _ _ _ => do
      rejectMisfit (unaryOperandMisfit prog op a (← operandTy prog a)) (do let _ ← typeArg prog a)
      let ta ← arg.run (op != .neg) false none false
      if op == .not && builtinTested ta then rejectFolded
      lift (methodUnaryTy prog op a ta)
    loc_eq := by intros; simp [locOfAs]
    run_eq := by intros; simp only [checkExprAs, arg.run_eq] }

def Node.binary {a b : Expr} (op : BinOp) (left : Node prog a) (right : Node prog b) :
    Node prog (.binary op a b) :=
  { loc := fun _ _ => pure none
    run := fun _ _ _ _ =>
      checkBinaryTemps prog (.binary op a b) fun delayed finish =>
        checkBinary prog op a b (typeArg prog a) (typeArg prog b)
          (left.run · delayed none false) (right.run · delayed none false)
          (match (generalizing := false) a with | .list _ es => ownArgs prog es | _ => pure ())
          (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b) finish
    loc_eq := by intros; simp [locOfAs]
    run_eq := by intros; unfold checkExprAs; simp only [left.run_eq, right.run_eq]; cases a <;> rfl }

mutual
def prepare (prog : Program) (s : State) : (e : Expr) → Node prog e
  | .call f es => (prepareArgs prog s es).node s f
  | .unary op a => .unary op (prepare prog s a)
  | .binary op a b => .binary op (prepare prog s a) (prepare prog s b)
  | e => ⟨fun sub b => locOfAs prog b e (mutable sub), fun r l t sc => checkExprAs prog r e l t sc,
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩

def prepareArgs (prog : Program) (s : State) : (es : List Expr) → Args prog es
  | [] => ⟨fun sub b os ps => originsOf prog b os ps [] (mutable sub),
      fun ps => changedArgs prog ps [], fun ps => locationArgs prog ps [],
      fun fit f ps => checkArgs prog fit f .call ps [],
      fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  | e :: es => (prepare prog s e).cons (prepareArgs prog s es)
end

def prepared (p : Program) (r : Bool) (e : Expr) (l : Bool) (t : Option Place) (sc : Bool) :
    CheckM Ty :=
  match e with
  | .call .. | .binary .. | .unary .. => fun s => (prepare p s e).run r l t sc s
  | _ => checkExprAs p r e l t sc

@[csimp] theorem checkExprAs_eq_prepared : @checkExprAs = prepared := by
  funext p r e l t sc s
  cases e <;> try rfl
  all_goals simp only [prepared, Node.run_eq]

end MojoGrimoire.Check.Probe
