import MojoGrimoireProofs.Soundness.StructFunctions

/-!
The initializer grammar of the first widening of `StructFunctions`.
It uses the original public rules for parameter types and field paths.
A recursive return inspects the argument list against the same signature,
without descending into the initializer a second time.
-/

namespace MojoGrimoire.Soundness.StructFunctions.v1
open MojoGrimoire.Core MojoGrimoire.Check

/-- A struct parameter or one of its struct fields, for forwarding. -/
def borrow (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .place p => (fieldRoot p).any fun x => (P.lookup x).any fun t =>
      (fieldPathTy prog t p).any fun u => (u matches .struct _)
  | _ => false

/-- The receiver and the borrowed structs whose scalar fields can be read. -/
def places (prog : Program) (name : Name) (ps : List Param) : List (Name × Ty) :=
  ("self", .struct name) :: ((ps.filter (structParam prog)).map fun p => (p.name, p.ty))

/-- The ordinary parameters of an effectful initializer have source names. -/
def ordinaryNames (prog : Program) (ps : List Param) : Bool :=
  ps.all fun p => (scalarParam p || structParam prog p) && !isTempName p.name

/-- Only a borrowed parameter or one of its struct fields may be forwarded.
The receiver itself can still contain uninitialized fields. -/
def forwarded (prog : Program) (name : Name) (ps : List Param) (a : Expr) : Bool :=
  borrow prog (places prog name ps) a && match a with
    | .place p => fieldRoot p != some "self"
    | _ => false

/-- Each forwarded argument must have a corresponding read-only struct parameter. -/
def forwarding (prog : Program) (name : Name) (ps : List Param) : List Expr → List Param → Bool
  | [], _ => true
  | a :: rest, params => (!forwarded prog name ps a || params.head?.any (structParam prog)) &&
      forwarding prog name ps rest params.tail

/-- No field is passed directly to a mutable parameter. -/
def mutableArgs (args : List Expr) (ps : List Param) : Bool :=
  (args.zip ps).all fun (a, p) => p.conv != .mutable || !(a matches .place (.field ..))

mutual
/-- Scalar expressions may read fields of the receiver and borrowed parameters
and pass borrows to ordinary functions. -/
def scalar (prog : Program) (name : Name) (ps : List Param) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => ((places prog name ps).lookup x).isNone
  | .place p => readsField prog (places prog name ps) p
  | .unary _ a => scalar prog name ps a
  | .binary _ a b => scalar prog name ps a && scalar prog name ps b
  | .call f args => ((places prog name ps).lookup f).isNone && structFree prog f &&
      (findCallee prog f).any (fun fd => mutableArgs args fd.params &&
        forwarding prog name ps args fd.params) &&
      actuals prog name ps args
  | _ => false

/-- The arguments of a nested call or recursive construction are scalar
expressions or borrowed struct places. -/
def actuals (prog : Program) (name : Name) (ps : List Param) : List Expr → Bool
  | [] => true
  | a :: rest => (scalar prog name ps a || forwarded prog name ps a) &&
      actuals prog name ps rest
end

/-- A literal or a scalar parameter of the destination type. -/
def atom (ps : List Param) (t : Ty) : Expr → Bool
  | .int _ => t == .int
  | .bool _ => t == .bool
  | .place (.var x) => ps.any fun p => p.name == x && p.ty == t && scalarParam p
  | _ => false

/-- The declared type of a nonempty field path of the receiver. -/
def target (prog : Program) (name : Name) : Place → Option Ty
  | p@(.field ..) => if fieldRoot p == some "self" then fieldPathTy prog (.struct name) p else none
  | _ => none

/-- A source other than a scalar expression can construct a struct field
when the receiver is known empty. Only fieldwise construction from atoms
is allowed here, even when other calls can use explicit initializers. -/
def source (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (t : Ty) (e : Expr) : Bool :=
  atom ps t e ||
    ((t == .int || t == .bool) && ordinaryNames prog ps && scalar prog name ps e) ||
    match e with
    | .place p => (t == .int || t == .bool) && target prog name p == some t
    | .call f args => fresh && t == .struct f && (findStruct prog f).any fun sd =>
        sd.init.isNone && sd.fieldwiseInit && args.length == sd.fields.length &&
          (args.zip (sd.fields.map (·.2))).all fun (a, u) => atom ps u a
    | _ => false

/-- A write to a parameter leaves the receiver alone. A field write, a
join and a loop each end the guarantee of an empty receiver. Statements
after returns must still belong to the same grammar. -/
def body (prog : Program) (name : Name) (ps : List Param) : Bool → List Stmt → Bool
  | _, [] => true
  | fresh, .ret none :: rest => body prog name ps fresh rest
  | fresh, .ret (some (.call f args)) :: rest =>
    f == name && ordinaryNames prog ps && actuals prog name ps args &&
      forwarding prog name ps args ps && mutableArgs args ps &&
      body prog name ps fresh rest
  | fresh, .assign (.var x) e :: rest =>
    ps.any (fun p => p.name == x && p.conv == .mutable && scalarParam p &&
      source prog name ps fresh p.ty e) && body prog name ps fresh rest
  | fresh, .assign p e :: rest =>
    (target prog name p).any (fun t => source prog name ps fresh t e) &&
      body prog name ps false rest
  | fresh, .ifElse c yes no :: rest =>
    source prog name ps fresh .bool c &&
      body prog name ps fresh yes && body prog name ps fresh no &&
      body prog name ps false rest
  | _, .whileLoop c loop :: rest =>
    source prog name ps false .bool c && body prog name ps false loop &&
      body prog name ps false rest
  | _, _ => false

/-- An explicit initializer with the receiver first, then scalar or borrowed
struct parameters. A struct without fields is already whole on entry. -/
def eligible (prog : Program) (sd : StructDecl) (fd : FunDecl) : Bool :=
  fd.name == "__init__" &&
    fd.params.head?.any (fun p => p.conv == .out && p.name == "self" && p.ty == .struct sd.name) &&
    fd.params.tail.all (fun p => scalarParam p || structParam prog p) &&
    body prog sd.name fd.params.tail (!sd.fields.isEmpty) fd.body

/-- The conditions on an initializer of the struct `name` with the parameters
`ps`: those on its program, and none of these types names origins. -/
structure InitShape (prog : Program) (name : Name) (ps : List Param) : Prop extends SourceShape prog where
  receiver : ownType (.struct name) = true
  params : ∀ p ∈ ps, ownType p.ty = true

theorem InitShape.places {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) :
    places prog name ps = initializerPlaces prog name ps :=
  congrArg (List.cons _) (congrArg (List.map _) (List.filter_congr fun p mem => structParam_eq prog (shape.params p mem)))

theorem InitShape.shapeAt {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) :
    ShapeAt prog (initializerPlaces prog name ps) where
  toSourceShape := shape.toSourceShape
  own x t named := by
    simp only [initializerPlaces, List.lookup_cons] at named
    split at named
    · cases named
      exact shape.receiver
    · exact ownLookup shape.params named

theorem ordinaryNames_eq {prog : Program} {ps : List Param} (own : ∀ p ∈ ps, ownType p.ty = true) :
    ordinaryNames prog ps = initializerParams prog ps := by
  rw [Bool.eq_iff_iff]
  simp only [ordinaryNames, initializerParams, List.all_eq_true]
  exact forall_congr' fun p => forall_congr' fun mem => by rw [structParam_eq prog (own p mem)]

theorem borrow_eq {prog : Program} {P : List (Name × Ty)} (shape : ShapeAt prog P) (e : Expr) :
    borrow prog P e = forwardPlace prog P e := by
  cases e with
  | place p =>
    simp only [borrow, forwardPlace, fieldRoot_eq]
    cases placeRoot p with
    | none => rfl
    | some x =>
      cases named : P.lookup x with
      | none => simp [named]
      | some t => simp only [Option.any_some, named, fieldPathTy_eq shape.toSourceShape (shape.own x t named)]; rfl
  | _ => simp only [borrow, forwardPlace]

theorem forwarded_eq {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) (a : Expr) :
    forwarded prog name ps a = initializerBorrow prog name ps a := by
  cases a <;> simp only [forwarded, initializerBorrow, shape.places, borrow_eq shape.shapeAt, fieldRoot_eq] <;> rfl

theorem forwarding_eq {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) (args : List Expr)
    {params : List Param} (own : ∀ p ∈ params, ownType p.ty = true) :
    forwarding prog name ps args params = initializerForward prog name ps args params := by
  induction args generalizing params with
  | nil => rfl
  | cons a rest ih =>
    have head : params.head?.any (structParam prog) = params.head?.any (Soundness.structParam prog) := by
      cases params with
      | nil => rfl
      | cons p _ => exact structParam_eq prog (own p (.head _))
    simp only [forwarding, initializerForward, forwarded_eq shape, ih fun p mem => own p (List.mem_of_mem_tail mem), head]

mutual
theorem scalar_eq {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) : (e : Expr) →
    sourceExpr prog e = true → scalar prog name ps e = initializerExpr prog name ps e
  | .place (.field ..), _ => by simp only [scalar, initializerExpr, shape.places, readsField_eq shape.shapeAt]
  | .call f args, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    have callee : ((findCallee prog f).any fun fd => mutableArgs args fd.params && forwarding prog name ps args fd.params) =
        (findCallee prog f).any fun fd => initializerActuals args fd.params && initializerForward prog name ps args fd.params := by
      cases found : findCallee prog f with
      | none => rfl
      | some fd =>
        simp only [Option.any_some, forwarding_eq shape args
          (shape.types fd (ordinaryCallee_mem (sourceCallee_ordinary calls.1) found))]
        rfl
    simp only [scalar, initializerExpr, shape.places, callee, actuals_eq shape args calls.2, opFree_eq calls.1]
  | .unary _ a, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [scalar, initializerExpr, calls.1, Bool.true_and, scalar_eq shape a calls.2]
  | .binary _ a b, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [scalar, initializerExpr, scalar_eq shape a calls.1, scalar_eq shape b calls.2]
  | .place (.var _), _ => by simp only [scalar, initializerExpr, shape.places]
  | .place (.index ..), _ | .place (.transferred _), _ | .place (.deref ..), _
  | .int _, _ | .num _, _ | .bool _, _ | .str _, _ | .transfer _, _ | .copy _, _ | .method .., _ | .list .., _
  | .listInit .., _ | .withDrops .., _ | .temp .., _ | .funRef _, _ | .callValue .., _ => rfl

theorem actuals_eq {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) : (args : List Expr) →
    sourceExprs prog args = true → actuals prog name ps args = initializerArgs prog name ps args
  | [], _ => rfl
  | a :: rest, calls => by
    simp only [sourceExprs, Bool.and_eq_true] at calls
    simp only [actuals, initializerArgs, scalar_eq shape a calls.1, forwarded_eq shape,
      actuals_eq shape rest calls.2]
end

theorem target_eq {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) (p : Place) :
    target prog name p = initializerField prog name p := by
  cases p <;> simp only [target, initializerField, fieldRoot_eq, fieldPathTy_eq shape.toSourceShape shape.receiver]

/-- An atom has the type of a literal or of a scalar parameter. -/
theorem atom_type {ps : List Param} {t : Ty} {e : Expr} (h : atom ps t e = true) : t = .int ∨ t = .bool := by
  unfold atom at h
  split at h
  · exact .inl (eq_of_beq h)
  · exact .inr (eq_of_beq h)
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, -, ⟨-, rfl⟩, scalar⟩ := h
    exact (scalarParam_parts scalar).2
  · cases h

/-- No place of the receiver or of a parameter has the name of a struct, when
none of them has. -/
theorem places_struct {prog : Program} {name f : Name} {ps : List Param} {sd : StructDecl}
    (found : findStruct prog f = some sd) (self : findStruct prog "self" = none)
    (names : ∀ p ∈ ps, findStruct prog p.name = none) : ((initializerPlaces prog name ps).lookup f).isNone = true := by
  rw [Option.isNone_iff_eq_none]
  apply lookup_absent
  simp only [initializerPlaces, List.map_cons, List.map_map, List.mem_cons, List.mem_map, List.mem_filter, not_or,
    not_exists, not_and]
  refine ⟨?_, fun p mem same => ?_⟩
  · rintro rfl
    rw [found] at self
    cases self
  · have none := names p mem.1
    rw [show p.name = f from same, found] at none
    cases none

theorem source_ops {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) {fresh : Bool} {t : Ty}
    {e : Expr} (self : findStruct prog "self" = none) (names : ∀ p ∈ ps, findStruct prog p.name = none)
    (calls : sourceExpr prog e = true) (h : source prog name ps fresh t e = true) :
    initializerSource prog name ps fresh t e = true := by
  simp only [source, Bool.or_eq_true] at h
  simp only [initializerSource, Bool.or_eq_true]
  refine h.imp (Or.imp id fun h => ?_) fun h => ?_
  · rw [scalar_eq shape e calls, ordinaryNames_eq shape.params] at h
    exact h
  · cases e with
    | place p => simpa only [target_eq shape] using h
    | call f args =>
      simp only [sourceExpr, Bool.and_eq_true] at calls
      simp only [Bool.and_eq_true, Option.any_eq_true] at h ⊢
      obtain ⟨same, sd, found, ⟨⟨init, field⟩, count⟩, atoms⟩ := h
      have ordinary := sourceCallee_ordinary calls.1
      have callee := calls.1
      simp only [sourceCallee, found, Bool.and_eq_true] at callee
      obtain ⟨-, ⟨⟨len, reg⟩, print⟩, own⟩ := callee
      refine ⟨⟨same, places_struct found self names⟩, sd, found, ⟨?_, count⟩, atoms⟩
      have tys : (sd.fields.all fun d => d.2 == .int || d.2 == .bool || (d.2 matches .struct _)) = true := by
        rw [List.all_eq_true] at atoms ⊢
        intro d mem
        obtain ⟨a, paired⟩ := exists_zip_of_mem (xs := args) (ys := sd.fields.map (·.2))
          (by simpa using (eq_of_beq count).symm) (List.mem_map_of_mem mem)
        rcases atom_type (atoms _ paired) with type | type <;> simp only at type <;> simp [type]
      have unheld : refOrigins prog _ = [] := (shape.plain.declares found ordinary.unheld).name ▸ shape.plain.unheld sd (shape.plain.declares found ordinary.unheld).mem
      simp only [fieldwiseStruct, len, ordinary.named, ordinary.noMethod, reg, print, own, init, field, unheld, List.isEmpty_nil,
        Option.isNone_none, Bool.and_self, Bool.true_and, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      exact fun d mem => ⟨⟨List.all_eq_true.mp tys d mem, shape.plain.noTypeValues
        (fun sd mem => typeValue_of_own (shape.members sd mem)) (shape.plain.declares found ordinary.unheld).mem d mem⟩,
        shape.plain.bare sd (shape.plain.declares found ordinary.unheld).mem d mem⟩
    | _ => cases h

/-- Each return in the public grammar is bare or constructs a replacement. -/
theorem body_ops {prog : Program} {name : Name} {ps : List Param} (shape : InitShape prog name ps) (fresh : Bool)
    (stmts : List Stmt) (self : findStruct prog "self" = none) (free : ∀ p ∈ ps, findStruct prog p.name = none)
    (calls : sourceBlock prog stmts = true) (h : body prog name ps fresh stmts = true) :
    initializerBlock prog name ps fresh stmts = true := by
  have names := ordinaryNames_eq (prog := prog) shape.params
  have args : mutableArgs = initializerActuals := rfl
  have value {fresh t e} := source_ops (name := name) (fresh := fresh) (t := t) (e := e) shape self free
  induction fresh, stmts using body.induct <;>
    simp only [body, names, args, target_eq shape, forwarding_eq shape _ shape.params, Bool.and_eq_true] at h <;>
    try contradiction
  all_goals simp only [sourceBlock, sourceStmt, sourceExpr, Bool.and_eq_true, true_and] at calls
  case case1 => simp only [initializerBlock]
  case case2 ih =>
    simp only [initializerBlock]
    exact ih calls h
  case case3 ih =>
    simp only [initializerBlock, Bool.and_eq_true]
    rw [actuals_eq shape _ calls.1.2] at h
    exact ⟨h.1, ih calls.2 h.2⟩
  case case4 ih =>
    simp only [initializerBlock, Bool.and_eq_true]
    refine ⟨?_, ih calls.2 h.2⟩
    rw [List.any_eq_true] at h ⊢
    obtain ⟨⟨p, mem, h⟩, -⟩ := h
    simp only [Bool.and_eq_true] at h
    exact ⟨p, mem, by simp only [Bool.and_eq_true]; exact ⟨h.1, value calls.1 h.2⟩⟩
  case case5 p _ _ other ih =>
    cases p with
    | var x => exact absurd rfl (other x)
    | _ =>
      simp only [initializerBlock, Bool.and_eq_true]
      refine ⟨?_, ih calls.2 h.2⟩
      rw [Option.any_eq_true] at h ⊢
      obtain ⟨⟨t, found, h⟩, -⟩ := h
      exact ⟨t, found, value calls.1.2 h⟩
  case case6 yes no rest =>
    simp only [initializerBlock, Bool.and_eq_true]
    exact ⟨⟨⟨value calls.1.1.1 h.1.1.1, yes calls.1.1.2 h.1.1.2⟩, no calls.1.2 h.1.2⟩, rest calls.2 h.2⟩
  case case7 loop rest =>
    simp only [initializerBlock, Bool.and_eq_true]
    exact ⟨⟨value calls.1.1 h.1.1, loop calls.1.2 h.1.2⟩, rest calls.2 h.2⟩

theorem eligible_ops {prog : Program} (shape : SourceShape prog) {sd : StructDecl} {fd : FunDecl}
    (mem : sd ∈ prog.structs) (init : sd.init = some fd) (h : eligible prog sd fd = true) :
    initializerEligible prog sd fd = true := by
  have own : ∀ p ∈ fd.params.tail, ownType p.ty = true :=
    fun p here => shape.initTypes sd mem fd init p (List.mem_of_mem_tail here)
  have params : (fd.params.tail.all fun p => scalarParam p || structParam prog p) =
      fd.params.tail.all fun p => scalarParam p || Soundness.structParam prog p := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact forall_congr' fun p => forall_congr' fun here => by rw [structParam_eq prog (own p here)]
  have shape' : InitShape prog sd.name fd.params.tail :=
    { shape with receiver := by simp [ownType, shape.plain.named sd mem], params := own }
  simp only [eligible, initializerEligible, params, Bool.and_eq_true] at h ⊢
  obtain ⟨calls, names⟩ := shape.inits sd mem fd init
  have self : findStruct prog "self" = none := by
    have first := h.1.1.2
    simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at first
    obtain ⟨p, head, ⟨-, named⟩, -⟩ := first
    exact named ▸ names p (List.mem_of_head? head)
  exact ⟨h.1, body_ops shape' _ _ self (fun p mem => names p (List.mem_of_mem_tail mem)) calls h.2⟩

end MojoGrimoire.Soundness.StructFunctions.v1
