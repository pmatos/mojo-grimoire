import MojoGrimoireProofs.Check.StateReads

/-!
Where the checker finds an operand: the places it points into, the places
it is read from once every operand of its operation is evaluated, and the
origins of what it refers to. Finding them only reads the state, so a
proof about an accepted call passes over them with these lemmas.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup

/-- Finding what a method name on a place calls reads the state. -/
theorem calledOn_readonly (prog : Program) (p : Place) (m : Name) (n : Nat) : ReadOnly (calledOn prog p m n) :=
  readonly_try ((type_readonly prog p).bind fun _ => Preserves.pure _) fun _ => Preserves.pure _

/-- Whether a variable hides a name is read from the state. -/
theorem findVar_readonly (x : Name) : ReadOnly (findVar x) :=
  Preserves.get.bind fun _ => Preserves.pure _

/-- The places that the pointer methods name are read from the state. -/
theorem pointees_readonly (prog : Program) (p : Place) (m : Name) : ReadOnly (pointees prog p m) := by
  unfold pointees
  exact readonly_try ((type_readonly prog p).bind fun _ => Preserves.pure _) fun _ => Preserves.pure _

/-- What a receiver that holds pointers points into is read from the state. -/
theorem openedSelf_readonly (prog : Program) (os : List OriginPart) (self : Option Param) (p : Place) :
    ReadOnly (openedSelf prog os self p) :=
  Preserves.get.bind fun _ => Preserves.pure _

mutual
/-- The places that an operand points into are read from the state. -/
theorem originPlaces_readonly (prog : Program) : (e : Expr) → ReadOnly (originPlaces prog e)
  | .place p => by
    rw [originPlaces]
    exact (intElemBool_preserves prog p).bind fun b => by cases b <;> exact Preserves.pure _
  | .call f args => by
    have inner := fun os ps => argPlaces_readonly prog os ps args
    rw [originPlaces]
    refine (findVar_readonly f).bind fun v => ?_
    split
    · exact Preserves.pure _
    · split
      · exact inner _ _
      · exact Preserves.pure _
  | .method p m args => by
    have inner := fun os ps => argPlaces_readonly prog os ps args
    rw [originPlaces]
    refine (pointees_readonly prog p m).bind fun r => ?_
    split
    · exact Preserves.pure _
    refine (calledOn_readonly prog p m _).bind fun sig => ?_
    split
    · refine (openedSelf_readonly prog _ _ p).bind fun _ => (inner _ _).bind fun _ => ?_
      split <;> exact Preserves.pure _
    · exact Preserves.pure _
  | .withDrops e .. => by rw [originPlaces]; exact originPlaces_readonly prog e
  | .int _ | .num _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list .. | .listInit ..
  | .temp .. | .callValue .. | .funRef _ => by
    rw [originPlaces]
    · exact Preserves.pure _
    all_goals intros; contradiction

/-- The places that the arguments of a call point into are read from the
state. -/
theorem argPlaces_readonly (prog : Program) (os : List OriginPart) :
    (ps : List Param) → (args : List Expr) → ReadOnly (argPlaces prog os ps args)
  | prm :: prms, a :: args => by
    have here := originPlaces_readonly prog a
    rw [argPlaces]
    refine (argPlaces_readonly prog os prms args).bind fun _ => ?_
    split
    · exact Preserves.get.bind fun _ => Preserves.pure _
    · split
      · split <;> exact Preserves.pure _
      · split
        · refine (intElemBool_preserves prog _).bind fun b => ?_
          cases b <;> exact Preserves.pure _
        · exact here.bind fun _ => Preserves.pure _
  | [], _ => by rw [argPlaces]; exact Preserves.pure _; all_goals (intros; contradiction)
  | _ :: _, [] => by rw [argPlaces]; exact Preserves.pure _; all_goals (intros; contradiction)
end

/-- The places that an operand is read from are read from the state. -/
theorem locsOf_readonly (prog : Program) (e : Expr) : ReadOnly (locsOf prog e) :=
  originPlaces_readonly prog e

/-- The type of a call whose origins are what it passes is found from the
state. -/
theorem settledResult_readonly (prog : Program) (e : Expr) (t : Option Ty) : ReadOnly (settledResult prog e t) := by
  unfold settledResult
  split
  · exact Preserves.get.bind fun _ => Preserves.pure _
  · exact Preserves.pure _

/-- The places that the pointers of a result point to are found from the
state. -/
theorem pointedLocs_readonly (prog : Program) (e : Expr) : ReadOnly (pointedLocs prog e) := by
  have shown (own : List OriginPart) (qs : List Place) : ReadOnly (qs.mapM fun q => do
      if let .index p _ := q then
        if (← placeTy prog (← typedPrefix prog p)) == .string then return if own.any (·.place == q) then q else p
      typedPrefix prog q) := by
    refine readonly_mapM _ (fun q => ?_) _
    split
    · refine (typedPrefix_readonly prog _).bind fun _ => (type_readonly prog _).bind fun _ => ?_
      split
      · exact Preserves.pure _
      · exact typedPrefix_readonly prog _
    · exact typedPrefix_readonly prog _
  unfold pointedLocs
  dsimp only
  split <;> refine Preserves.bind ?_ fun _ => (settledResult_readonly prog _ _).bind fun _ => shown _ _
  all_goals first
    | exact Preserves.pure _
    | exact readonly_try ((type_readonly prog _).bind fun _ => Preserves.pure _) fun _ => Preserves.pure _

/-- The elements that a view shows are found from the state. -/
theorem viewedLocs_readonly (prog : Program) (e : Expr) (ps : List Place) : ReadOnly (viewedLocs prog e ps) := by
  unfold viewedLocs
  refine (pointedLocs_readonly prog e).bind fun _ => ?_
  dsimp only
  repeat' first
    | exact Preserves.pure _
    | (refine (type_readonly prog _).bind fun _ => ?_)
    | split

mutual
/-- The places that an operand is read from late are read from the state. -/
theorem lateLocs_readonly (prog : Program) : (e : Expr) → ReadOnly (lateLocs prog e)
  | .place (.index q i) => by
    have inner := lateLocs_readonly prog i
    rw [lateLocs]
    refine (intElemBool_preserves prog _).bind fun b => ?_
    cases b
    · exact Preserves.pure _
    · exact inner.bind fun _ => Preserves.pure _
  | .withDrops (.place (.index q i)) .. => by
    have inner := lateLocs_readonly prog i
    rw [lateLocs]
    refine (intElemBool_preserves prog _).bind fun b => ?_
    cases b
    · exact locsOf_readonly prog _
    · exact inner.bind fun _ => Preserves.pure _
  | .call f args | .withDrops (.call f args) .. => by
    have inner := getterArgLocs_readonly prog f (calleeParams prog f) args
    rw [lateLocs]
    split
    · exact inner.bind fun _ => Preserves.pure _
    · exact (locsOf_readonly prog _).bind fun _ => viewedLocs_readonly prog _ _
  | .place (.var _) | .place (.deref ..) | .place (.field ..) | .place (.transferred _) => by
    rw [lateLocs]
    · exact Preserves.pure _
    all_goals intros; contradiction
  | .withDrops (.place (.var _)) .. | .withDrops (.place (.deref ..)) .. | .withDrops (.place (.field ..)) ..
  | .withDrops (.place (.transferred _)) ..
  | .withDrops (.int _) .. | .withDrops (.num _) .. | .withDrops (.bool _) .. | .withDrops (.str _) ..
  | .withDrops (.transfer _) .. | .withDrops (.copy _) .. | .withDrops (.method ..) .. | .withDrops (.unary ..) ..
  | .withDrops (.binary ..) .. | .withDrops (.list ..) .. | .withDrops (.listInit ..) ..
  | .withDrops (.withDrops ..) .. | .withDrops (.temp ..) .. | .withDrops (.callValue ..) ..
  | .withDrops (.funRef _) ..
  | .int _ | .num _ | .bool _ | .str _ | .transfer _ | .copy _ | .method .. | .unary .. | .binary .. | .list ..
  | .listInit .. | .temp .. | .callValue .. | .funRef _ => by
    rw [lateLocs]
    · exact (locsOf_readonly prog _).bind fun _ => viewedLocs_readonly prog _ _
    all_goals simp

/-- The places that the arguments of a late getter are read from are read
from the state. -/
theorem getterArgLocs_readonly (prog : Program) (f : Name) :
    (ps : List Param) → (es : List Expr) → ReadOnly (getterArgLocs prog f ps es)
  | _, [] => by rw [getterArgLocs]; exact Preserves.pure _
  | ps, e :: es => by
    have here := lateLocs_readonly prog e
    have rest := getterArgLocs_readonly prog f ps.tail es
    have elems : ∀ t es', e = .list t es' → ReadOnly (elemLocsList prog es') := by
      intro t es' eq
      subst eq
      exact elemLocsList_readonly prog es'
    have dropped : ∀ t es' a b c, e = .withDrops (.list t es') a b c → ReadOnly (elemLocsList prog es') := by
      intro t es' a b c eq
      subst eq
      exact elemLocsList_readonly prog es'
    rw [getterArgLocs.eq_def]
    dsimp only
    split
    · exact (Preserves.pure _).bind fun _ => rest.bind fun _ => Preserves.pure _
    · split
      · exact (elems _ _ rfl).bind fun _ => rest.bind fun _ => Preserves.pure _
      · exact (dropped _ _ _ _ _ rfl).bind fun _ => rest.bind fun _ => Preserves.pure _
      · exact here.bind fun _ => rest.bind fun _ => Preserves.pure _

/-- The places that the elements of a literal are read from are read from
the state. -/
theorem elemLocsList_readonly (prog : Program) : (es : List Expr) → ReadOnly (elemLocsList prog es)
  | [] => by rw [elemLocsList]; exact Preserves.pure _
  | e :: es => by
    have rest := elemLocsList_readonly prog es
    have here := elemLocs_readonly prog e
    rw [elemLocsList]
    exact here.bind fun _ => rest.bind fun _ => Preserves.pure _

/-- The places that an element of a literal is read from are read from the
state. -/
theorem elemLocs_readonly (prog : Program) : (e : Expr) → ReadOnly (elemLocs prog e)
  | .list _ es => by rw [elemLocs]; exact elemLocsList_readonly prog es
  | .place p => by
    have here := lateLocs_readonly prog (.place p)
    rw [elemLocs, nestedLocs] <;> first | exact here | (intros; contradiction)
  | .withDrops e a b c => by
    have here := lateLocs_readonly prog (.withDrops e a b c)
    rw [elemLocs, nestedLocs] <;> first | exact here | (intros; contradiction)
  | .call f args => by
    have here := lateLocs_readonly prog (.call f args)
    rw [elemLocs, nestedLocs] <;> first | exact here | (intros; contradiction)
  | .int _ | .num _ | .bool _ | .str _ | .transfer _ | .copy _ | .method .. | .unary .. | .binary ..
  | .listInit .. | .temp .. | .callValue .. | .funRef _ => by
    rw [elemLocs, nestedLocs, lateLocs]
    · exact (locsOf_readonly prog _).bind fun _ => viewedLocs_readonly prog _ _
    all_goals intros; contradiction
end

/-- Whether a place passes on a reference that may be changed through is
read from the state. -/
theorem passedMutable_readonly (p : Place) : ReadOnly (passedMutable p) :=
  (Preserves.get.bind fun _ => Preserves.pure _ : ReadOnly (placeMutable p)).bind fun _ => Preserves.pure _

mutual
/-- Where an operand is located is read from the state. -/
theorem locOfAs_readonly (prog : Program) (strict : Bool) (mutableOf : Place → CheckM Bool)
    (probe : ∀ p, ReadOnly (mutableOf p)) : (e : Expr) → ReadOnly (locOfAs prog strict e mutableOf)
  | .place p => by
    rw [locOfAs]
    exact Preserves.get.bind fun _ => (probe p).bind fun _ => Preserves.pure _
  | .call f args => by
    have inner := fun os ps => originsOf_readonly prog strict mutableOf probe os ps args
    rw [locOfAs]
    refine (findVar_readonly f).bind fun v => ?_
    split
    · exact Preserves.pure _
    · split
      · exact inner _ _
      · exact Preserves.pure _
  | .method p m args => by
    have inner := fun os ps => originsOf_readonly prog strict mutableOf probe os ps args
    rw [locOfAs]
    refine (pointees_readonly prog p m).bind fun r => ?_
    split
    · exact Preserves.pure _
    refine (calledOn_readonly prog p m _).bind fun sig => ?_
    split
    · refine (inner _ _).bind fun r => ?_
      split
      · refine (openedSelf_readonly prog _ _ p).bind fun _ => ?_
        split
        · split
          · exact Preserves.get.bind fun _ => (probe p).bind fun _ => Preserves.pure _
          · exact Preserves.pure _
        · exact Preserves.pure _
      · exact Preserves.pure _
    · exact Preserves.pure _
  | .withDrops e .. => by rw [locOfAs]; exact locOfAs_readonly prog strict mutableOf probe e
  | .int _ | .num _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list .. | .listInit ..
  | .temp .. | .callValue .. | .funRef _ => by
    rw [locOfAs]
    · exact Preserves.pure _
    all_goals intros; contradiction

/-- The origins of the arguments of a call are read from the state. -/
theorem originsOf_readonly (prog : Program) (strict : Bool) (mutableOf : Place → CheckM Bool)
    (probe : ∀ p, ReadOnly (mutableOf p)) (os : List OriginPart) :
    (ps : List Param) → (args : List Expr) → ReadOnly (originsOf prog strict os ps args mutableOf)
  | prm :: prms, a :: args => by
    have here := locOfAs_readonly prog strict mutableOf probe a
    have located (k : List Place × Bool → CheckM (Option (List Place × Bool))) (d : Option (List Place × Bool))
        (each : ∀ r, ReadOnly (k r)) : ReadOnly (do
          match ← locOfAs prog strict a mutableOf with
          | some r => k r
          | none => pure d) :=
      here.bind fun r => by cases r <;> first | exact each _ | exact Preserves.pure _
    rw [originsOf]
    refine (originsOf_readonly prog strict mutableOf probe os prms args).bind fun r => ?_
    split
    · split
      · exact Preserves.get.bind fun _ => Preserves.pure _
      · split
        · split
          · refine (intElemBool_preserves prog _).bind fun b => ?_
            split
            · exact Preserves.pure _
            · refine here.bind fun r => ?_
              split <;> exact Preserves.pure _
          · refine here.bind fun r => ?_
            split <;> exact Preserves.pure _
        · exact Preserves.get.bind fun _ => Preserves.pure _
    · exact Preserves.pure _
  | [], _ => by rw [originsOf]; exact Preserves.pure _; all_goals (intros; contradiction)
  | _ :: _, [] => by rw [originsOf]; exact Preserves.pure _; all_goals (intros; contradiction)
end

/-- Where an operand is located, as a borrow of it finds, is read from the
state. -/
theorem locOf_readonly (prog : Program) (e : Expr) : ReadOnly (locOf prog e) :=
  Preserves.get.bind fun _ => locOfAs_readonly prog _ _ passedMutable_readonly e

/-- Where a place passed to a call is, is read from the state. -/
theorem passedPlace_readonly (prog : Program) (c : Conv) (p : Place) : ReadOnly (passedPlace prog c p) := by
  have shapeOne (q : Place) : ReadOnly (placeShape prog q) := by
    unfold placeShape
    exact readonly_try ((shape_readonly prog q).bind fun _ => Preserves.pure _) fun _ => Preserves.pure _
  have direct (vars : List VarState) : ReadOnly (do
      let shapes ← (resolvePlace vars p).mapM (placeShape prog)
      pure ({ conv := c, place := p, places := resolvePlace vars p, shapes } : PassedLoc)) :=
    (readonly_mapM _ shapeOne _).bind fun _ => Preserves.pure _
  unfold passedPlace
  apply Preserves.get.bind; intro s
  dsimp only
  split
  · apply (readonly_try (placeShapes_readonly prog p) fun _ => Preserves.pure _).bind; intro shapes
    split
    · exact Preserves.pure _
    · exact direct _
  · exact direct _

/-- Whether the locations of a call overlap changes nothing. -/
theorem exclusive_readonly (locs : List PassedLoc) : ReadOnly (checkExclusive locs) := by
  have go (rest seen : List PassedLoc) : ReadOnly (checkExclusive.go rest seen) := by
    induction rest generalizing seen with
    | nil => exact Preserves.pure ()
    | cons l rest ih =>
      rw [checkExclusive.go]
      dsimp only
      split
      · intro s t a bad; contradiction
      · exact ih _
  unfold checkExclusive
  split
  · intro s t a bad; contradiction
  · exact go locs []

end MojoGrimoire.Check
