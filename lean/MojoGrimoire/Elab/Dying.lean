import MojoGrimoire.Elab.LiveStmt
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

These rules also hold for `self` in `__deinit__` (#799). `Elab/ReadOrder`
orders the fields that die at one operation.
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

/-- The assigned parts among `parts` but the fields of the parameters that
die field by field: each such field is a slot of its own already, and a
part inside one is a slot below it (#916). -/
def keptParts (dying : List (Name × List Name)) (parts : List Place) : List Place :=
  parts.filter fun q => (dying.lookup (splitPlace q).1).isNone || 1 < (splitPlace q).2.length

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

/-- The statements `pre` with the drop of the old value of the parameter
`x`, which dies field by field, after the last of them that uses one of
its fields (`liveStmt`), or before them all when none does. -/
def oldWholeDrop (prog : Program) (sl : Slots) (env : TyEnv) (x : Name) (fs : List Name)
    (pre : List Stmt) : List Stmt :=
  let used (s : Stmt) := (liveStmt prog sl env s []).any fun q => fs.any (q == .field (.var x) ·)
  match (List.range pre.length).reverse.find? fun i => (pre[i]?.map used).getD false with
  | some i => pre.take (i + 1) ++ .drop (.var x) :: pre.drop (i + 1)
  | none => .drop (.var x) :: pre

/-- The body `b` of a method that assigns its `deinit` parameter `x` whole,
at the top of the body: the old value dies whole, its `__deinit__` and
then its fields, at its last use before the first such assignment, as the
old value of a variable does, and the new value then dies field by field
(#918, #1592). `dying` maps each such parameter to its fields. -/
def wholeDrops (prog : Program) (sl : Slots) (env : TyEnv) (dying : List (Name × List Name))
    (b : List Stmt) : List Stmt :=
  dying.foldl (fun b (x, fs) =>
    match b.findIdx? (fun | .assign (.var y) _ => y == x | _ => false) with
    | some k => oldWholeDrop prog sl env x fs (b.take k) ++ b.drop k
    | none => b) b

end MojoGrimoire.Elab
