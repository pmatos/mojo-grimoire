import MojoGrimoire.Elab.Live
import MojoGrimoire.Check.Env

/-!
The parameters that die in a method (#842).

A method that takes `deinit self`, or a `deinit` argument of type `Self`,
consumes that value, and Mojo destroys it field by field, as the `self`
of a `__deinit__`: each field still held dies after its own last use, a
field moved out is not destroyed, and the struct's own `__deinit__` never
runs. Each field of such a parameter is a slot of its own
(`dyingParams`), and the fields whose values are dropped are owned at the
place of their parameter (`ownedSlots`).

Fields of one parameter that die at one operation die in the order that
the operation reads them, the first read first (`readBlock`); fields that
die where no operation reads them, at the start of the body or of a
branch, or after a loop, die in the order of the struct's fields. The
`__deinit__` of a struct keeps the order of its fields everywhere (#799).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The fields `fs`, each name once, at its first place. -/
def firstFields : List (Name × Ty) → List (Name × Ty)
  | [] => []
  | (f, t) :: rest => (f, t) :: (firstFields rest).filter (·.1 != f)

/-- The fields of the struct of the `deinit` parameter `prm`, each with its
type; none for another parameter. -/
def dyingFields (prog : Program) (prm : Param) : List (Name × Ty) :=
  if prm.conv == .deinit then
    match prm.ty with
    | .struct s => ((findStruct prog s).map (firstFields ·.fields)).getD []
    | _ => []
  else []

/-- The `deinit` parameters among `params` whose struct is known, each with
the names of its fields: those parameters die field by field. -/
def dyingParams (prog : Program) (params : List Param) : List (Name × List Name) :=
  params.filterMap fun prm =>
    if prm.conv == .deinit then
      match prm.ty with
      | .struct s => (findStruct prog s).map fun sd => (prm.name, (firstFields sd.fields).map (·.1))
      | _ => none
    else none

/-- The assigned parts among `parts` of the parameters that do not die
field by field: a field of one that does is a slot of its own already. -/
def keptParts (dying : List (Name × List Name)) (parts : List Place) : List Place :=
  parts.filter fun q => (dying.lookup (splitPlace q).1).isNone

@[simp] theorem keptParts_nil (parts : List Place) : keptParts [] parts = parts :=
  List.filter_eq_self.mpr fun _ _ => rfl

/-- The slots of the fields of the `deinit` parameter `prm` whose values are
dropped, in the order of the fields. -/
def dyingSlots (prog : Program) (prm : Param) : List Place :=
  ((dyingFields prog prm).filter (needsDrop ·.2)).map (.field (.var prm.name) ·.1)

/-- The slots of the parameters among `params` whose values a function
drops, in the order they die when several die at once: the last parameter
first, a `var` or `mut` one whole, and a `deinit` one field by field. -/
def ownedSlots (prog : Program) (params : List Param) : List Place :=
  params.reverse.flatMap fun prm => paramSlots [.owned, .mutable] [prm] ++ dyingSlots prog prm

/-- The place that the operand `e` reads, if it reads one. -/
def operandPlace : Expr → Option Place
  | .place p | .transfer p | .copy p => some p
  | .withDrops e _ _ _ => operandPlace e
  | _ => none

/-- The places that the operation `e` reads directly, in order. -/
def opPlaces : Expr → List Place
  | .withDrops e _ _ _ => opPlaces e
  | .call _ args | .list _ args | .listInit _ args => args.filterMap operandPlace
  | .method p _ args => p :: args.filterMap operandPlace
  | .unary _ a => [a].filterMap operandPlace
  | .binary _ a b => [a, b].filterMap operandPlace
  | .copy p => [p]
  | _ => []

/-- The places that the operation at the top of the statement `s` reads
directly, in order. -/
def stmtOps : Stmt → List Place
  | .print args => args.filterMap operandPlace
  | .decl _ _ (some e) | .refDecl _ e | .assign _ e | .expr e | .discard e => opPlaces e
  | _ => []

/-- Where the places `ops` first read the slot `q`: past them when they do
not read it. -/
def readRank (ops : List Place) (q : Place) : Nat := ops.findIdx (placeOverlaps · q)

/-- Whether `p` and `q` are fields of one parameter among `xs`. -/
def sameDying (xs : List Name) : Option Place → Option Place → Bool
  | some p, some q => xs.contains (splitPlace p).1 && (splitPlace p).1 == (splitPlace q).1
  | _, _ => false

/-- Inserts `a` at the front of `as`, sorted, past the fields of its
parameter that the places `ops` read first; `key` gives the slot of each. -/
def insertRead {α : Type} (xs : List Name) (ops : List Place) (key : α → Option Place) (a : α) :
    List α → List α
  | [] => [a]
  | b :: bs =>
    if sameDying xs (key a) (key b) && readRank ops ((key b).getD (.var "")) < readRank ops ((key a).getD (.var ""))
    then b :: insertRead xs ops key a bs else a :: b :: bs

/-- The slots `ds` with the fields of each parameter among `xs` in the
order that the places `ops` read them, the others where they are. -/
def readOrder (xs : List Name) (ops ds : List Place) : List Place :=
  ds.foldr (insertRead xs ops some) []

/-- The slot that the statement `s` drops, if it drops one. -/
def dropOf : Stmt → Option Place
  | .drop p | .dropIfPresent p => some p
  | _ => none

mutual
/-- The place `p` with the drops in its indices in read order. -/
def readPlace (xs : List Name) : Place → Place
  | .var x => .var x
  | .field p f => .field (readPlace xs p) f
  | .index p i => .index (readPlace xs p) (readExpr xs i)
  | .transferred p => .transferred (readPlace xs p)

/-- The expression `e` with the fields of the parameters among `xs` that
each operation drops in the order that it reads them. -/
def readExpr (xs : List Name) : Expr → Expr
  | .place p => .place (readPlace xs p)
  | .transfer p => .transfer (readPlace xs p)
  | .copy p => .copy (readPlace xs p)
  | .call f args => .call f (readExprs xs args)
  | .method p m args => .method (readPlace xs p) m (readExprs xs args)
  | .unary op a => .unary op (readExpr xs a)
  | .binary op a b => .binary op (readExpr xs a) (readExpr xs b)
  | .list t es => .list t (readExprs xs es)
  | .listInit u es => .listInit u (readExprs xs es)
  | .withDrops e pre early post =>
    .withDrops (readExpr xs e) (readOrder xs (opPlaces e) pre) (readOrder xs (opPlaces e) early)
      (readOrder xs (opPlaces e) post)
  | .temp x v => .temp x (readExpr xs v)
  | .int k => .int k
  | .bool b => .bool b
  | .str t => .str t

/-- The expressions `es`, each with its drops in read order. -/
def readExprs (xs : List Name) : List Expr → List Expr
  | [] => []
  | e :: es => readExpr xs e :: readExprs xs es
end

mutual
/-- The statement `s` with the fields of the parameters among `xs` that
each operation in it drops in the order that it reads them. -/
def readStmt (xs : List Name) : Stmt → Stmt
  | .ifElse c a b => .ifElse (readExpr xs c) (readBlock xs [] a) (readBlock xs [] b)
  | .whileLoop c body => .whileLoop (readExpr xs c) (readBlock xs [] body)
  | .decl x t init => .decl x t (init.map (readExpr xs))
  | .refDecl x e => .refDecl x (readExpr xs e)
  | .assign p e => .assign (readPlace xs p) (readExpr xs e)
  | .expr e => .expr (readExpr xs e)
  | .discard e => .discard (readExpr xs e)
  | .print args => .print (readExprs xs args)
  | .ret value => .ret (value.map (readExpr xs))
  | s => s

/-- The block `b`, whose drops before its first statement die where `ops`
read them, with the fields of the parameters among `xs` that die at each
statement in the order that its operation reads them. -/
def readBlock (xs : List Name) (ops : List Place) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    match dropOf s with
    | some _ => insertRead xs ops dropOf s (readBlock xs ops rest)
    | none => readStmt xs s :: readBlock xs (stmtOps s) rest
end

/-- A parameter whose fields are dropped dies field by field. -/
theorem dyingSlots_nil (prog : Program) (params : List Param) (none : dyingParams prog params = [])
    (prm : Param) (mem : prm ∈ params) : dyingSlots prog prm = [] := by
  have absent := List.filterMap_eq_nil_iff.mp none prm mem
  unfold dyingSlots dyingFields
  cases hc : prm.conv == .deinit with
  | false => rfl
  | true =>
    simp only [hc, ite_true] at absent ⊢
    cases ht : prm.ty with
    | struct s =>
      rw [ht] at absent
      cases hs : findStruct prog s with
      | none => simp [hs]
      | some sd => simp [hs] at absent
    | _ => rfl

/-- Without a `deinit` parameter no parameter dies field by field. -/
theorem dyingParams_nil (prog : Program) (params : List Param) (none : ∀ prm ∈ params, prm.conv ≠ .deinit) :
    dyingParams prog params = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro prm mem
  simp [none prm mem]

/-- With no parameter that dies field by field, the slots a function owns
are those of its `var` and `mut` parameters, the last first. -/
theorem ownedSlots_eq (prog : Program) (params : List Param) (none : dyingParams prog params = []) :
    ownedSlots prog params = (paramSlots [.owned, .mutable] params).reverse := by
  have each := dyingSlots_nil prog params none
  clear none
  induction params with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih (fun prm mem => each prm (List.mem_cons_of_mem _ mem))
    have head := each a List.mem_cons_self
    have single : (paramSlots [.owned, .mutable] [a]).reverse = paramSlots [.owned, .mutable] [a] := by
      simp only [paramSlots, List.filter_cons, List.filter_nil]
      split <;> simp
    have split : paramSlots [.owned, .mutable] (a :: rest) =
        paramSlots [.owned, .mutable] [a] ++ paramSlots [.owned, .mutable] rest := by
      simp only [paramSlots, List.filter_cons, List.filter_nil]
      split <;> simp
    rw [split, List.reverse_append, single, ← tail]
    simp [ownedSlots, head]


/-- Each name of `firstFields fs` appears once. -/
theorem firstFields_nodup (fs : List (Name × Ty)) : ((firstFields fs).map (·.1)).Nodup := by
  induction fs with
  | nil => exact List.nodup_nil
  | cons pair rest ih =>
    obtain ⟨f, t⟩ := pair
    simp only [firstFields, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter, not_exists, not_and]
    refine ⟨fun q h eq => by simp [eq] at h, ?_⟩
    exact ih.sublist (List.filter_sublist.map _)

/-- Each field of `firstFields fs` is a field of `fs`. -/
theorem mem_firstFields {fs : List (Name × Ty)} {pair : Name × Ty} (mem : pair ∈ firstFields fs) : pair ∈ fs := by
  induction fs with
  | nil => cases mem
  | cons head rest ih =>
    obtain ⟨f, t⟩ := head
    simp only [firstFields, List.mem_cons, List.mem_filter] at mem
    rcases mem with eq | ⟨inner, _⟩
    · exact eq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih inner)

/-- A slot of a parameter is a slot of its variable. -/
theorem root_of_ownedSlot (prog : Program) (prm : Param) (q : Place)
    (mem : q ∈ paramSlots [.owned, .mutable] [prm] ++ dyingSlots prog prm) : (splitPlace q).1 = prm.name := by
  rcases List.mem_append.mp mem with whole | field
  · simp only [paramSlots, List.mem_map, List.mem_filter, List.mem_singleton] at whole
    obtain ⟨_, ⟨rfl, _⟩, rfl⟩ := whole
    rfl
  · simp only [dyingSlots, List.mem_map] at field
    obtain ⟨_, _, rfl⟩ := field
    simp [splitPlace, splitPlace.indexed]

/-- The slots of one parameter are distinct. -/
theorem paramOwned_nodup (prog : Program) (prm : Param) :
    (paramSlots [.owned, .mutable] [prm] ++ dyingSlots prog prm).Nodup := by
  have names : ((dyingFields prog prm).map (·.1)).Nodup := by
    unfold dyingFields
    split
    · split
      · rename_i s _
        cases found : findStruct prog s <;> simp [firstFields_nodup]
      · simp
    · simp
  have fields : (dyingSlots prog prm).Nodup := by
    have sub := names.sublist ((List.filter_sublist (p := fun x : Name × Ty => needsDrop x.2)).map (fun x : Name × Ty => x.1))
    unfold dyingSlots
    exact (List.pairwise_map.mp sub).map _ (fun a b ne eq => ne (Place.field.inj eq).2)
  by_cases hd : prm.conv = .deinit
  · have none : paramSlots [.owned, .mutable] [prm] = [] := by simp [paramSlots, hd]
    rw [none, List.nil_append]; exact fields
  · have none : dyingSlots prog prm = [] := by simp [dyingSlots, dyingFields, hd]
    rw [none, List.append_nil]
    simp only [paramSlots, List.filter_cons, List.filter_nil]
    split <;> simp

/-- The slots a function owns are distinct when its parameters' names are. -/
theorem ownedSlots_nodup (prog : Program) (params : List Param) (distinct : (params.map Param.name).Nodup) :
    (ownedSlots prog params).Nodup := by
  induction params with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have split : ownedSlots prog (a :: rest) =
        ownedSlots prog rest ++ (paramSlots [.owned, .mutable] [a] ++ dyingSlots prog a) := by
      simp [ownedSlots]
    rw [split, List.nodup_append]
    refine ⟨ih tail, paramOwned_nodup prog a, ?_⟩
    intro q mem r mem' eq
    subst eq
    have root := root_of_ownedSlot prog a q mem'
    simp only [ownedSlots, List.mem_flatMap, List.mem_reverse] at mem
    obtain ⟨b, inRest, inB⟩ := mem
    have root' := root_of_ownedSlot prog b q inB
    exact fresh (by rw [← root, root']; exact List.mem_map_of_mem inRest)

/-- A slot that a function owns is a whole `var` or `mut` parameter, or a
field of a `deinit` parameter. -/
theorem mem_ownedSlots {prog : Program} {params : List Param} {q : Place} (mem : q ∈ ownedSlots prog params) :
    (∃ prm ∈ params, q = .var prm.name ∧ (prm.conv = .owned ∨ prm.conv = .mutable) ∧ needsDrop prm.ty = true) ∨
    ∃ prm ∈ params, prm.conv = .deinit ∧ ∃ s sd f t, prm.ty = .struct s ∧ findStruct prog s = some sd ∧
      (f, t) ∈ sd.fields ∧ q = .field (.var prm.name) f := by
  simp only [ownedSlots, List.mem_flatMap, List.mem_reverse, List.mem_append] at mem
  obtain ⟨prm, inParams, whole | field⟩ := mem
  · simp only [paramSlots, List.mem_map, List.mem_filter, List.mem_singleton] at whole
    obtain ⟨q, ⟨rfl, kind⟩, rfl⟩ := whole
    refine .inl ⟨q, inParams, rfl, ?_, by simp_all⟩
    cases h : q.conv <;> simp_all
  · refine .inr ⟨prm, inParams, ?_⟩
    have hc : prm.conv = .deinit := by
      cases h : prm.conv <;> simp_all [dyingSlots, dyingFields]
    refine ⟨hc, ?_⟩
    cases ht : prm.ty with
    | struct s =>
      cases found : findStruct prog s with
      | none => simp [dyingSlots, dyingFields, hc, ht, found] at field
      | some sd =>
        simp only [dyingSlots, dyingFields, hc, ht, found, beq_self_eq_true, ite_true, Option.map_some,
          Option.getD_some, List.mem_map, List.mem_filter] at field
        obtain ⟨⟨f, t⟩, ⟨inFirst, _⟩, rfl⟩ := field
        exact ⟨s, sd, f, t, rfl, found, mem_firstFields inFirst, rfl⟩
    | _ => simp [dyingSlots, dyingFields, hc, ht] at field

/-- Inserting after operands that read nothing keeps the order. -/
theorem insertRead_none {α : Type} (xs : List Name) (key : α → Option Place) (a : α) (l : List α) :
    insertRead xs [] key a l = a :: l := by
  cases l with
  | nil => rfl
  | cons b bs => simp [insertRead, readRank]

/-- A block of drops and `pass` statements is in read order already. -/
theorem readBlock_plain (xs : List Name) (b : List Stmt)
    (plain : ∀ s ∈ b, s = .pass ∨ (dropOf s).isSome) : readBlock xs [] b = b := by
  induction b with
  | nil => simp [readBlock]
  | cons s rest ih =>
    have tail := ih (fun t h => plain t (List.mem_cons_of_mem _ h))
    rcases plain s List.mem_cons_self with rfl | hd
    · simp [readBlock, dropOf, readStmt, stmtOps, tail]
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hd
      simp [readBlock, hq, tail, insertRead_none]

/-- Drops are in read order already at the start of a block. -/
theorem readBlock_drops (xs : List Name) (owned d : List Place) (ifPresent : Place → Bool) :
    readBlock xs [] (drops owned d ifPresent) = drops owned d ifPresent := by
  apply readBlock_plain
  intro s mem
  unfold drops at mem
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp mem
  right; split <;> rfl

/-- Drops followed by `pass` statements are in read order already. -/
theorem readBlock_drops_passes (xs : List Name) (owned d : List Place) (ifPresent : Place → Bool) (n : Nat) :
    readBlock xs [] (drops owned d ifPresent ++ List.replicate n .pass) = drops owned d ifPresent ++ List.replicate n .pass := by
  apply readBlock_plain
  intro s mem
  rcases List.mem_append.mp mem with dropped | passed
  · unfold drops at dropped
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp dropped
    right; split <;> rfl
  · exact .inl (List.eq_of_mem_replicate passed)

end MojoGrimoire.Elab
