import MojoGrimoire.Check.ElaborationBodies
import MojoGrimoire.Check.ProgramCases
import MojoGrimoire.Check.TypePhase

/-!
The declaration and member traversal of the type phase preserves successful
results under elaboration, including the complete ordered list of missing
returns. The hypothesis covers only bodies of the input program. All
signature, struct-resolution, copying and declaration-order decisions are
compared directly, including incomplete metadata and duplicate names.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

abbrev Carries {ε α β : Type} (f : α → β) (a : Except ε α) (b : Except ε β) : Prop := ∀ v, a = .ok v → b = .ok (f v)

theorem same {ε α : Type} (a : Except ε α) : Carries id a a := fun _ h => h

theorem ret {ε α β : Type} {f : α → β} (a : α) : Carries f (pure a : Except ε α) (pure (f a)) := by intro b h; cases h; rfl

theorem seq {ε α β γ δ : Type} {f : α → β} {g : γ → δ} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Carries f a b) (later : ∀ v, Carries g (s v) (t (f v))) :
  Carries g (a >>= s) (b >>= t) := by
  intro x ok
  cases h : a with
  | error err => rw [h] at ok; cases ok
  | ok v => rw [first v h]; rw [h] at ok; exact later v x ok

def stepMap {α β : Type} (f : α → β) : ForInStep α → ForInStep β
  | .yield a => .yield (f a)
  | .done a => .done (f a)

theorem loop {ε α β γ : Type} (xs : List α) (f : β → γ) (start : β)
    (s : α → β → Except ε (ForInStep β)) (t : α → γ → Except ε (ForInStep γ))
    (step : ∀ x ∈ xs, ∀ b, Carries (stepMap f) (s x b) (t x (f b))) :
    Carries f (forIn xs start s) (forIn xs (f start) t) := by
  induction xs generalizing start with
  | nil => exact ret _
  | cons x rest ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply seq (step x List.mem_cons_self start)
    intro b; cases b with
    | done a => exact ret _
    | yield a => exact ih _ (fun y mem => step y (List.mem_cons_of_mem _ mem))

abbrev Checks (a b : Except CheckError BodyResult) := ∀ r events, a = .ok (r,events) → ∃ emitted, b = .ok (r,emitted)

theorem located_carries (w : Name) (a b : Except CheckError BodyResult) (h : Checks a b) : Carries id (located w a) (located w b) := by
  intro ms ok
  cases ha : a with
  | error err => rw [ha] at ok; cases ok
  | ok pair =>
    obtain ⟨r,events⟩ := pair
    obtain ⟨emitted,hb⟩ := h r events ha
    rw [ha] at ok
    simpa only [hb,located,id_eq] using ok

/-- Type validation carries each missing return to the same declaration.
Instantiation events are handled by their separate pass. -/
abbrev TypeResults (old new : BodyCheck) := Checks (old .type .ends) (new .type .ends)

def appendMember {α : Type} (m : Option MemberAction) (missing : List Rejection) (finish : List Rejection → Except Rejection α) : Except Rejection α :=
  match m with
  | none => finish missing
  | some (w,c) => do let ms ← located w (c .type .ends); finish (missing ++ ms)

theorem sameMember {α : Type} (old new : Option MemberAction) (h : MemberSim TypeResults old new) (ms : List Rejection)
    (finish : List Rejection → Except Rejection α) : Carries id (appendMember old ms finish) (appendMember new ms finish) := by
  cases old with
  | none => cases new with
    | none => exact same _
    | some later => cases later; cases h
  | some first =>
    obtain ⟨w,c⟩ := first
    cases new with
    | none => cases h
    | some later =>
      obtain ⟨v,d⟩ := later
      obtain ⟨rfl,h⟩ := h
      exact seq (located_carries w _ _ h) fun _ => same _

theorem step_id {α : Type} : stepMap (@id α) = id := by funext a; cases a <;> rfl

theorem checkComparable_eq (p : Program) (sd : StructDecl) :
    checkComparable (elabStruct p sd) = checkComparable sd := by
  simp only [checkComparable, findMethod_eq]
  cases findMethod sd "__lt__" <;> rfl

theorem suppliedMethod_eq (p : Program) (sd : StructDecl) (m : Member) :
    suppliedMethod (elabStruct p sd) m = suppliedMethod sd m := by
  cases m <;> simp [suppliedMethod, elabStruct, List.getElem?_map, Option.any_map, elabFun]

theorem struct_carries (p : Program) (strict : Bool) (sim : Bodies p strict TypeResults) (i : Nat) (sd : StructDecl)
    (hs : p.structs[i]? = some sd) (ms : List Member) :
    Carries id (checkStruct p strict sd ms) (checkStruct (elabProgram p) strict (elabStruct p sd) ms) := by
  have n : (elabStruct p sd).name = sd.name := rfl
  have fields : (elabStruct p sd).fields = sd.fields := rfl
  have copying : (elabStruct p sd).copying = sd.copying := rfl
  have init : (elabStruct p sd).init.isNone = sd.init.isNone := by simp [elabStruct]
  simp only [checkStruct_eq,orderedMembers_eq,repeatedBefore_eq,n,fields,copying,init,
    checkCopying_eq,rejectedCycle_eq,checkComparable_eq,suppliedMethod_eq]
  apply seq (f := id) _ (fun _ => same _)
  apply loop
  intro m _ missing
  rw [step_id]
  apply seq (f := id) (same _)
  intro _
  cases dup : repeatedBefore sd (orderedMembers sd ms) m with
  | some name =>
    simp only [Except.bind, bind, pure, Except.pure]
    intro v ok
    cases ok
  | none =>
    simp only [Except.bind, bind, pure, Except.pure]
    let finish (out : List Rejection) : Except Rejection (ForInStep (List Rejection)) := do
      if m == .init then
        (checkCopying p sd (sd.copying == .implicit)).mapError (⟨sd.name, ·⟩)
      return .yield out
    have paired := sameMember _ _ (member_sim p strict sim i sd hs m) missing finish
    cases head : memberCheck p strict sd (resolvedInOrder p) m <;> cases lowered : memberCheck (elabProgram p) strict (elabStruct p sd) (resolvedInOrder (elabProgram p)) m
    all_goals rw [head, lowered] at paired; exact paired

abbrev Sim {ε α β : Type} (r : α → β → Prop) (s : Except ε α) (t : Except ε β) : Prop :=
  ∀ a, s = .ok a → ∃ b, t = .ok b ∧ r a b

theorem sim_pure {ε α β : Type} {r : α → β → Prop} {a : α} {b : β} (h : r a b) : Sim r (pure a : Except ε α) (pure b) := by
  intro x ok; cases ok; exact ⟨_,rfl,h⟩

theorem sim_bind {ε α β γ δ : Type} {r : α → β → Prop} {u : γ → δ → Prop} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Sim r a b) (later : ∀ a b, r a b → Sim u (s a) (t b)) :
  Sim u (a >>= s) (b >>= t) := by
  intro x ok
  cases h : a with
  | error err => rw [h] at ok; cases ok
  | ok v =>
    obtain ⟨w,ok',paired⟩ := first v h
    rw [h] at ok; rw [ok']; exact later v w paired x ok

theorem sim_carry {ε α β γ δ : Type} {f : α → β} {u : γ → δ → Prop} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Carries f a b) (later : ∀ a, Sim u (s a) (t (f a))) :
  Sim u (a >>= s) (b >>= t) := by
  apply sim_bind (r := fun x y => y = f x)
  · exact fun v h => ⟨_,first v h,rfl⟩
  · rintro v _ rfl; exact later v

def stepRel {α β : Type} (r : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | .yield a,.yield b | .done a,.done b => r a b
  | _,_ => False

theorem sim_loop {ε α β γ : Type} (xs : List α) (r : β → γ → Prop) (i : β) (j : γ) (start : r i j)
    (s : α → β → Except ε (ForInStep β)) (t : α → γ → Except ε (ForInStep γ))
    (step : ∀ x ∈ xs, ∀ b c, r b c → Sim (stepRel r) (s x b) (t x c)) :
    Sim r (forIn xs i s) (forIn xs j t) := by
  induction xs generalizing i j with
  | nil => exact sim_pure start
  | cons x rest ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply sim_bind (step x List.mem_cons_self i j start)
    intro b c ok
    cases b <;> cases c
    · exact sim_pure ok
    · cases ok
    · cases ok
    · exact ih _ _ ok (fun y mem => step y (List.mem_cons_of_mem _ mem))

/-- Elaboration keeps which declarations are functions, and their names. -/
theorem declFun_eq (p : Program) :
    declFun (elabProgram p).funs.toArray = fun d => (declFun p.funs.toArray d).map (elabFun p) := by
  funext d
  cases d with
  | func i => simp [declFun, elabProgram, List.getElem?_map]
  | struct i ms => rfl

/-- Elaboration finds the same later function of a name, elaborated. -/
theorem laterDecl_eq (p : Program) (name : Name) :
    laterDecl (elabProgram p) name = (laterDecl p name).map (elabFun p) := by
  have same : (fun fd : FunDecl => fd.name == name) ∘ elabFun p = fun fd => fd.name == name := rfl
  simp only [laterDecl, declOrder_eq, declFun_eq, ← List.map_filterMap, List.filter_map, same,
    List.getElem?_map]

/-- A later function of a name is reported the same way under elaboration,
which keeps its parameters and its result. -/
theorem laterDecls_eq (p : Program) (started : List Name) (name : Name) :
    laterDecls (elabProgram p) started name = laterDecls p started name := by
  unfold laterDecls
  rw [laterDecl_eq]
  cases laterDecl p name with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, resolveSignature_eq]
    rfl

abbrev Structs := List (StructDecl × List Member)
abbrev Acc := List Rejection × List Name × Structs × List Name

def lowerEntry (p : Program) (d : StructDecl × List Member) : StructDecl × List Member := (elabStruct p d.1,d.2)

def lowerAcc (p : Program) (a : Acc) : Acc := (a.1,a.2.1,a.2.2.1.map (lowerEntry p),a.2.2.2)

def AccRel (p : Program) (a b : Acc) : Prop := b = lowerAcc p a ∧ ∀ v ∈ a.2.2.1, ∃ i : Nat, p.structs[i]? = some v.1

theorem finish_sim {ε α β γ δ : Type} {r : α → β → Prop} {g : γ → δ} {a : Except ε α} {b : Except ε β}
    {s : α → Except ε γ} {t : β → Except ε δ} (first : Sim r a b) (later : ∀ x y, r x y → Carries g (s x) (t y)) :
  Carries g (a >>= s) (b >>= t) := by
  intro z ok
  cases h : a with
  | error err => rw [h] at ok; cases ok
  | ok x =>
    obtain ⟨y,hy,hr⟩ := first x h
    rw [h] at ok; rw [hy]; exact later x y hr z ok

theorem types_carry (p : Program) (strict : Bool) (sim : Bodies p strict TypeResults) :
    Carries id (checkTypes p strict) (checkTypes (elabProgram p) strict) := by
  have names : (elabProgram p).structs.map (·.name) = p.structs.map (·.name) := by simp [elabProgram,elabStruct]
  have fs : (elabProgram p).funs = p.funs.map (elabFun p) := rfl
  have ss : (elabProgram p).structs = p.structs.map (elabStruct p) := rfl
  have nameFun fd : (elabFun p fd).name = fd.name := rfl
  have params fd : (elabFun p fd).params = fd.params := rfl
  have result fd : (elabFun p fd).result = fd.result := rfl
  have nameStruct sd : (elabStruct p sd).name = sd.name := rfl
  simp only [checkTypes_eq,names,findFun_eq,Option.isSome_map,declOrder_eq]
  apply seq (same _); intro
  cases dupe : (p.structs.map (·.name)).find? (fun n => (findFun p n).isSome) with
  | some n => intro u h; cases h
  | none =>
    apply finish_sim (r := AccRel p)
    · apply sim_loop
      · exact ⟨rfl,by simp⟩
      · intro d _ a b pair; obtain ⟨rfl,original⟩ := pair
        cases d with
        | func i =>
          cases lookup : p.funs[i]? with
          | none =>
            simp only [fs,List.getElem?_map,lookup,Option.map_none]
            exact sim_pure ⟨rfl,original⟩
          | some fd =>
            simp only [fs,List.getElem?_map,lookup,Option.map_some,nameFun,params,result,
              checkSignature_eq,resolveSignature_eq,laterDecls_eq,lowerAcc]
            by_cases duplicate : a.2.1.contains fd.name = true
            · simp only [duplicate,ite_true]; intro z ok; cases ok
            · simp only [duplicate]
              apply sim_carry (same _); intro
              apply sim_carry (same _); intro
              apply sim_carry (same _); intro started
              by_cases main : (fd.name == "main") = true
              · simp only [main,ite_true]
                apply sim_carry (same _); intro
                split
                next _ =>
                  apply sim_carry (located_carries _ _ _ (sim.funs _ _ lookup)); intro ms
                  apply sim_carry (same _); intro
                  exact sim_pure ⟨rfl,original⟩
                next bad => intro z ok; cases ok
              · simp only [main]
                apply sim_carry (located_carries _ _ _ (sim.funs _ _ lookup)); intro ms
                apply sim_carry (same _); intro
                exact sim_pure ⟨rfl,original⟩
        | struct i ms =>
          cases lookup : p.structs[i]? with
          | none =>
            simp only [ss,List.getElem?_map,lookup,Option.map_none]
            exact sim_pure ⟨rfl,original⟩
          | some sd =>
            simp only [ss,List.getElem?_map,lookup,Option.map_some,nameStruct,List.length_map,resolveStruct_eq,lowerAcc]
            apply sim_carry (same _); intro started
            apply sim_pure
            refine ⟨rfl, ?_⟩
            intro entry membership
            rcases List.mem_cons.mp membership with eq | mem
            · cases eq; exact ⟨i,lookup⟩
            · exact original entry mem
    · intro a b pair; obtain ⟨rfl,original⟩ := pair
      simp only [lowerAcc, ← List.map_reverse, List.forIn_map]
      apply seq (f := id) _ (fun _ => ret _)
      apply loop
      intro entry mem missing
      obtain ⟨sd,ms⟩ := entry
      obtain ⟨i,lookup⟩ := original _ (List.mem_reverse.mp mem)
      apply seq (struct_carries p strict sim i sd lookup ms)
      intro more; exact ret _

end MojoGrimoire.Check.ValidationPreservation
