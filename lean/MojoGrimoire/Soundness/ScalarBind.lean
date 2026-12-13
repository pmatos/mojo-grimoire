import MojoGrimoire.Soundness.ScalarArgs

/-!
Binding a value allocates a fresh cell. Binding a place keeps its
entire path, so two mutable parameters can name disjoint fields of
one struct. Read-only arguments can share a part, but a mutable one
must be disjoint from every other argument. Temporaries are fresh and
distinct. Lists are always borrowed at cell roots.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The places that the arguments pass to mutable parameters, in order. -/
def argLocs : List Param → List Arg → List Nat
  | prm :: prms, .place r :: as =>
    if prm.conv == .mutable then r.loc :: argLocs prms as else argLocs prms as
  | _ :: prms, _ :: as => argLocs prms as
  | _, _ => []

/-- The cells of the temporaries that the arguments `as` pass, in order. -/
def tempLocs : List Arg → List Nat
  | .temp r :: as => r.loc :: tempLocs as
  | .tempBack _ r :: as => r.loc :: tempLocs as
  | _ :: as => tempLocs as
  | [] => []

/-- Loading the arguments preserves the places passed to mutable parameters. -/
theorem argLocs_map (store : Array Value) :
    ∀ (params : List Param) (ps : List Pending),
    argLocs params (ps.map (pendingValue store)) = placeLocs params ps
  | [], _ => rfl
  | _ :: _, [] => rfl
  | prm :: prms, p :: ps => by
    rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
      simp [argLocs, placeLocs, pendingValue, argLocs_map store prms ps]

/-- A list without repeats keeps none under a map that is injective on it. -/
theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (d : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (d.imp_of_mem fun ha hb ne same => ne (inj _ ha _ hb same))

/-- A variable passed to a `mut` parameter is one of the arguments. -/
theorem mem_mutNames {x : Name} : ∀ {args : List Expr} {params : List Param},
    x ∈ mutNames args params → ∃ prm, (.place (.var x), prm) ∈ args.zip params
  | a :: args, prm :: prms, mem => by
    simp only [mutNames, List.mem_append] at mem
    rcases mem with here | there
    · refine ⟨prm, ?_⟩
      have same : a = .place (.var x) := by
        split at here
        · split at here <;> simp_all
        · simp at here
      simp [same]
    · obtain ⟨q, hq⟩ := mem_mutNames there
      exact ⟨q, by simp [hq]⟩
  | [], _, mem | _ :: _, [], mem => by simp [mutNames] at mem

/-- The interpreter allocates a new cell exactly after the previous store. -/
theorem allocRoot (w : Value) (m : Machine) :
    Executes (alloc w) m (fun r store => r = ⟨m.store.size, []⟩ ∧ store = m.store.push w) :=
  fun _ => ⟨rfl, rfl, rfl⟩

/-- A parameter receives a fresh cell for an argument passed by value,
a temporary, or the exact reference passed for it, including its path. -/
def BoundCell (store : Array Value) (params : List Param) (args : List Arg)
    (prm : Param) (b : Name × Binding) : Prop :=
  (store.size ≤ b.2.ref.loc ∧ ∃ v, (prm, Arg.value v) ∈ params.zip args) ∨
    (b.2.ref.loc ∈ tempLocs args ∧ b.2.owned = false ∧
      ((prm, .temp b.2.ref) ∈ params.zip args ∨ ∃ u, (prm, .tempBack u b.2.ref) ∈ params.zip args)) ∨
    (prm, .place b.2.ref) ∈ params.zip args ∧ b.2.owned = (prm.conv == .owned) ∧ b.2.ty = prm.ty

/-- Two places passed in a call may overlap only when both parameters
are read-only. Distinct fields of one cell are disjoint. -/
def PlacesApart : List Param → List Arg → Prop
  | p :: ps, .place r :: args =>
    (∀ q s, (q, .place s) ∈ ps.zip args → Overlaps r s → p.conv = .read ∧ q.conv = .read) ∧
      PlacesApart ps args
  | _ :: ps, _ :: args => PlacesApart ps args
  | _, _ => True

/-- The location of every mutable place is counted among the mutable arguments. -/
theorem mem_argLocs {p : Param} {r : Ref} (writable : p.conv = .mutable) :
    ∀ {ps args}, (p, Arg.place r) ∈ List.zip ps args → r.loc ∈ argLocs ps args
  | [], _, h | _ :: _, [], h => by simp at h
  | q :: ps, a :: args, h => by
    rcases List.mem_cons.mp h with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simp [argLocs, writable]
    · have later := mem_argLocs writable mem
      cases a <;> simp [argLocs, later]
      split <;> simp [later]

variable {prog : Program} {outer : Env} {store : Array Value} {p : Param} {r : Ref}

/-- Every place argument is in an allocated cell named by the caller. -/
theorem ArgAt.named {parts} (h : ArgAt prog outer store p (.place r) parts) :
    r.loc < store.size ∧ ∃ b ∈ outer, b.2.ref.loc = r.loc := by
  rcases h with ⟨_, _, named, _, slot, _⟩ | ⟨_, ⟨b, mem, eq, _⟩, _, _, part, _⟩ |
    ⟨_, _, ⟨b, mem, eq, _⟩, _, _, _, slot, _⟩
  · exact ⟨(getElem?_eq_some_iff.mp slot).choose, named⟩
  · exact ⟨partAt_lt part, b, mem, eq⟩
  · exact ⟨(getElem?_eq_some_iff.mp slot).choose, b, mem, by rw [eq]⟩

/-- With mutable arguments restricted to scalar roots, a place is
either such a scalar or a read-only borrow of a struct or list. -/
theorem ArgAt.rootCases (h : ArgAt prog outer store p (.place r)) :
    (p.conv = .mutable ∧ r.path = [] ∧ ∃ w, store[r.loc]? = some w ∧ ScalarValue p.ty w) ∨
    (p.conv = .read ∧ (StructRoot store r ∨ ∃ u es, p.ty = .list u ∧ store[r.loc]? = some (.list es))) := by
  rcases h with ⟨writable, path, _, rest⟩ | ⟨⟨read, _⟩ | ⟨bad, _⟩, _, root, _⟩ | ⟨read, _, _, u, ty, es, slot, _⟩
  · exact .inl ⟨writable, path, rest⟩
  · exact .inr ⟨read, .inl root⟩
  · cases bad
  · exact .inr ⟨read, .inr ⟨u, es, ty, slot⟩⟩

/-- In calls restricted to mutable scalar roots, distinct mutable
locations suffice. Such a location cannot also hold a struct or list. -/
theorem PlacesApart.ofRoots : ∀ {ps args},
    (∀ p a, (p, a) ∈ List.zip ps args → ArgAt prog outer store p a) →
    (argLocs ps args).Nodup → PlacesApart ps args
  | [], _, _, _ | _ :: _, [], _, _ => trivial
  | p :: ps, a :: args, typed, distinct => by
    have later : ∀ q b, (q, b) ∈ ps.zip args → ArgAt prog outer store q b :=
      fun q b h => typed q b (.tail _ h)
    cases a with
    | value | temp | tempBack => exact PlacesApart.ofRoots (ps := ps) (args := args) later distinct
    | place r =>
      have tail : (argLocs ps args).Nodup := by
        simp only [argLocs] at distinct
        split at distinct
        · exact (List.nodup_cons.mp distinct).2
        · exact distinct
      refine ⟨?_, PlacesApart.ofRoots later tail⟩
      intro q s mem over
      have impossible {i j : Nat} {t otherTy : Ty} {v : Value} (eq : i = j)
          (slot : store[i]? = some v) (scalar : ScalarValue t v)
          (other : (∃ n fs, store[j]? = some (.struct n fs)) ∨
            ∃ u es, otherTy = .list u ∧ store[j]? = some (.list es)) :
          False := by
        rw [eq] at slot
        rcases other with ⟨_, _, held⟩ | ⟨_, _, _, held⟩ <;> rw [slot] at held <;> cases held <;> cases scalar
      rcases (typed p _ (.head _)).rootCases with ⟨writable, _, _, slot, scalar⟩ | ⟨ro, cell⟩ <;>
        rcases (later q _ mem).rootCases with ⟨writable', _, _, slot', scalar'⟩ | ⟨ro', cell'⟩
      · have fresh : r.loc ∉ argLocs ps args := by simpa [argLocs, writable, tail] using distinct
        exact absurd (over.1.symm ▸ mem_argLocs writable' mem) fresh
      · exact (impossible over.1 slot scalar cell').elim
      · exact (impossible over.1.symm slot' scalar' cell).elim
      · exact ⟨ro, ro'⟩

/-- Recover the caller-relative cell facts needed at a return from
a call with root scalar mutation and read-only struct and list arguments. -/
theorem BoundCell.roots {ps args b} (h : BoundCell store ps args p b)
    (typed : ∀ q a, (q, a) ∈ ps.zip args → ArgAt prog outer store q a) :
    store.size ≤ b.2.ref.loc ∨
    (b.2.ref.loc ∈ argLocs ps args ∧ (∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) ∧
      b.2.owned = false ∧ b.2.ref.path = [] ∧
      ∃ w, store[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨
    (b.2.ref.loc ∈ tempLocs args ∧ b.2.owned = false) ∨
    (p.conv = .read ∧ (StructRoot store b.2.ref ∨
      ∃ u es, p.ty = .list u ∧ store[b.2.ref.loc]? = some (.list es)) ∧
      ∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) := by
  rcases h with fresh | temp | ⟨mem, owned, ty⟩
  · exact .inl fresh.1
  · exact .inr (.inr (.inl ⟨temp.1, temp.2.1⟩))
  have arg := typed _ _ mem
  rcases arg.rootCases with ⟨writable, path, value⟩ | ⟨read, root⟩
  · exact .inr (.inl ⟨mem_argLocs writable mem, arg.named.2, by rw [owned, writable]; rfl, path, by rw [ty]; exact value⟩)
  · exact .inr (.inr (.inr ⟨read, root, arg.named.2⟩))

/-- The existing ordinary call and initializer proofs use signatures
that exclude lists. -/
theorem notListParam {prog : Program} {prm : Param}
    (h : scalarParam prm = true ∨ structParam prog prm = true) : ∀ u, prm.ty ≠ .list u := by
  rcases h with scalar | struct
  · rcases (scalarParam_parts scalar).2 with ty | ty <;> simp [ty]
  · obtain ⟨_, ty⟩ := structParam_ty struct
    simp [ty]

/-- Reading a whole struct parameter through its path when binding it
leaves the store unchanged. -/
theorem readStructPart {prog : Program} {m : Machine} {r : Ref} {S : Name} {w : Value}
    (part : partAt m.store r = some w) (typed : WholeValue prog (.struct S) w) :
    ReadOnly (readRef r false) m w := by
  obtain ⟨cell, slot, inner⟩ := Option.bind_eq_some_iff.mp part
  have initialized := typed.initialized
  obtain ⟨s, fs, rfl⟩ := typed.structShape
  unfold readRef readValue
  refine (inspectPart slot inner).bind ?_
  simp only [initialized]
  exact ReadOnly.pure _ _

/-- A scalar at the root of a cell rules out a struct at that root. -/
theorem ScalarValue.ne_struct {t : Ty} {v : Value} (h : ScalarValue t v) {s fs} :
    v ≠ .struct s fs := by
  cases h <;> simp

/-- A borrowed place is read in place. Its root need not be whole.
Lists are always at roots. -/
theorem ArgAt.readPlace {parts} {m : Machine} (h : ArgAt prog outer m.store p (.place r) parts) :
    ∃ w, ReadOnly (readRef r false) m w ∧ partAt m.store r = some w ∧ ParamValue prog p.ty w ∧
      (r.path = [] ∨ StructBorrow parts p ∧ (∀ u, p.ty ≠ .list u) ∧ StructRoot m.store r) := by
  rcases h with ⟨_, path, _, w, slot, typed⟩ | ⟨kind, _, root, w, part, whole⟩ |
    ⟨_, path, _, _, _, es, slot, typed⟩
  · have top : r = ⟨r.loc, []⟩ := congrArg (Ref.mk r.loc) path
    rw [top]
    exact ⟨w, readRoot slot typed false, by rw [partAt_root]; exact slot, .inl (.scalar typed), .inl rfl⟩
  · refine ⟨w, ?_, part, .inl whole, .inr ⟨kind, ?_, root⟩⟩
    · generalize p.ty = t at whole
      cases whole with
      | scalar sc =>
        obtain ⟨_, slot, inner⟩ := Option.bind_eq_some_iff.mp part
        exact readPart slot inner sc false
      | struct sd fs => exact readStructPart part (.struct sd fs)
    · intro u eq
      rw [eq] at whole
      cases whole with
      | scalar sc => cases sc
  · have top : r = ⟨r.loc, []⟩ := congrArg (Ref.mk r.loc) path
    rw [top]
    exact ⟨_, readListRoot slot, by rw [partAt_root]; exact slot, typed.param prog, .inl rfl⟩

/-- Binding arguments whose places are apart gives each parameter a complete
value of its type. Two parameters may overlap only when both are read-only.
Each temporary is bound at the root and remains borrowed. -/
theorem bindParams_scalar {parts} {prog : Program} {outer : Env} (fuel : Nat) :
    ∀ {params : List Param} {as : List Arg} (m : Machine),
    (∀ prm ∈ params, prm.conv ≠ .out) →
    as.length = params.length → (∀ prm a, (prm, a) ∈ params.zip as → ArgAt prog outer m.store prm a parts) →
    PlacesApart params as → (tempLocs as).Nodup →
    (∀ l ∈ tempLocs as, ∀ b ∈ outer, b.2.ref.loc ≠ l) →
    Executes (bindParams prog fuel params as) m (fun env store => ParamCellsAt parts prog params store env ∧
      Overwrites [] m.store store ∧ (∀ q b, (q, b) ∈ params.zip env → BoundCell m.store params as q b) ∧
      ∀ l ∈ tempLocs as, ∃ b ∈ env, b.2.ref = ⟨l, []⟩ ∧ b.2.owned = false)
  | [], [], m, _, _, _, _, _, _ =>
    Executes.pure ⟨ParamCells.nil _ _ parts, Overwrites.refl _ _, by simp, by simp [tempLocs]⟩
  | [], _ :: _, _, _, length, _, _, _, _ | _ :: _, [], _, _, length, _, _, _, _ => by simp at length
  | prm :: prms, a :: as, m, noOut, length, typed, apart, tempDistinct, outside => by
    have notOut : (prm.conv == .out) = false := by
      have absent := noOut prm (by simp)
      cases hc : prm.conv <;> first | rfl | exact absurd hc absent
    have here := typed prm a (by simp)
    have tail : PlacesApart prms as := by
      cases a <;> first | exact apart | exact apart.2
    have later : ∀ q b, (q, b) ∈ prms.zip as → ArgAt prog outer m.store q b parts :=
      fun q b mem => typed q b (.tail _ mem)
    have restTemps : (tempLocs as).Nodup := by
      rcases a with _ | _ | _ | _ <;> simp only [tempLocs] at tempDistinct <;>
        first | exact tempDistinct | exact (List.nodup_cons.mp tempDistinct).2
    have laterTemp (l) (mem : l ∈ tempLocs as) : l ∈ tempLocs (a :: as) := by
      cases a <;> simp [tempLocs, mem]
    rw [bindParams]
    simp only [notOut, Bool.false_eq_true, ↓reduceIte]
    apply (bindParams_scalar fuel m (fun q mem => noOut q (by simp [mem])) (by simpa using length)
      later tail restTemps
      (fun l mem => outside l (laterTemp l mem))).bind
    rintro rest state ⟨cells, grown, past, bound⟩
    have boundLater (l) (mem : l ∈ tempLocs as) (b : Name × Binding) :
        ∃ c ∈ b :: rest, c.2.ref = ⟨l, []⟩ ∧ c.2.owned = false := by
      obtain ⟨c, hc, eq, owned⟩ := bound l mem
      exact ⟨c, .tail _ hc, eq, owned⟩
    have restLocs (b) (mem : b ∈ rest) : b.2.ref.loc < state.store.size := by
      obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length mem
      obtain ⟨-, r, w, binding, part, -⟩ := cells.cells q b hq
      rw [binding]
      exact partAt_lt part
    have widen (q b) (mem : (q, b) ∈ prms.zip rest) :
        BoundCell m.store (prm :: prms) (a :: as) q b := by
      rcases past q b mem with ⟨high, v, passed⟩ | ⟨inTemps, owned, origin⟩ | ⟨place, eq⟩
      · exact .inl ⟨high, v, .tail _ passed⟩
      · refine .inr (.inl ⟨laterTemp _ inTemps, owned, ?_⟩)
        rcases origin with arg | ⟨u, arg⟩
        · exact .inl (.tail _ arg)
        · exact .inr ⟨u, .tail _ arg⟩
      · exact .inr (.inr ⟨.tail _ place, eq⟩)
    have prepend (b) (first : BoundCell m.store (prm :: prms) (a :: as) prm b) :
        ∀ q c, (q, c) ∈ (prm :: prms).zip (b :: rest) →
          BoundCell m.store (prm :: prms) (a :: as) q c := by
      intro q c mem
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact first
      · exact widen q c mem
    have tempAway (r : Ref) (mem : r.loc ∈ tempLocs (a :: as)) (fresh : r.loc ∉ tempLocs as)
        (below : r.loc < m.store.size) : ∀ q c, (q, c) ∈ prms.zip rest → ¬ Overlaps r c.2.ref := by
      intro q c hc over
      have eq := over.1
      rcases past q c hc with ⟨high, -⟩ | ⟨inTemps, -⟩ | ⟨place, -⟩
      · omega
      · exact fresh (eq.symm ▸ inTemps)
      · obtain ⟨d, hd, same⟩ := (later _ _ place).named.2
        exact outside _ mem d hd (same.trans eq.symm)
    cases a with
    | value v =>
      apply (allocRoot v.narrow state).bind
      rintro _ last ⟨rfl, pushed⟩
      have kept : ∀ i < state.store.size, last.store[i]? = state.store[i]? := fun i lt => by
        rw [pushed, Array.getElem?_push]; simp [Nat.ne_of_lt lt]
      refine Executes.pure ⟨(cells.grow kept).cons rfl _ v.narrow rfl
        (by rw [partAt_root, pushed]; simp) (.inl (.scalar here.narrow)) (.inl rfl) fun q c hc over => ?_, ?_, ?_, ?_⟩
      · have := restLocs c (List.of_mem_zip hc).2
        exact absurd over.1 (by simp only; omega)
      · rw [pushed]
        exact grown.trans (Overwrites.push _ _ _)
      · exact prepend _ (.inl ⟨grown.size, v, .head _⟩)
      · exact fun l mem => boundLater l (by simpa [tempLocs] using mem) _
    | place r =>
      obtain ⟨below, d, hd, same⟩ := here.named
      have current := here.overwrite grown
      obtain ⟨v, read, slot, value, root⟩ := current.readPlace (m := state)
      apply (read.bind (f := fun _ => pure ()) (ReadOnly.pure () state)).bindExec
      simp only [pure_bind]
      refine Executes.pure ⟨cells.cons rfl r v rfl slot value root ?_, grown,
        prepend _ (.inr (.inr ⟨.head _, rfl, rfl⟩)), fun l mem => boundLater l (by simpa [tempLocs] using mem) _⟩
      intro q c hc over
      have eq : r.loc = c.2.ref.loc := over.1
      rcases past q c hc with ⟨high, -⟩ | ⟨inTemps, _⟩ | ⟨place, _⟩
      · omega
      · exact absurd (same.trans eq) (outside _ (laterTemp _ inTemps) d hd)
      · exact apart.1 q _ place over
    | tempBack base r =>
      obtain ⟨conv, path, w, slot, typed⟩ := here
      have notOwned : (prm.conv == .owned) = false := by simp [conv]
      have root : r = ⟨r.loc, []⟩ := congrArg (Ref.mk r.loc) path
      have fresh : r.loc ∉ tempLocs as := (List.nodup_cons.mp tempDistinct).1
      have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
      have slot' := (grown.outside below (by simp)).trans slot
      simp only [pure_bind]
      refine Executes.pure ⟨cells.cons rfl ⟨r.loc, []⟩ w (by rw [root]; simp [notOwned])
        (by rw [partAt_root]; exact slot') (.inl (.scalar typed)) (.inl rfl) fun q c hc over => ?_, grown, ?_, ?_⟩
      · exact absurd over (tempAway r (by simp [tempLocs]) fresh below q c hc)
      · exact prepend _ (.inr (.inl ⟨by simp [tempLocs], rfl, .inr ⟨base, .head _⟩⟩))
      · intro l mem
        simp only [tempLocs, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨_, .head _, by rw [root], rfl⟩
        · exact boundLater l mem _
    | temp r =>
      obtain ⟨conv, path, -, w, slot, whole⟩ := here
      have notOwned : (prm.conv == .owned) = false := by simp [conv]
      have root : r = ⟨r.loc, []⟩ := congrArg (Ref.mk r.loc) path
      have fresh : r.loc ∉ tempLocs as := (List.nodup_cons.mp tempDistinct).1
      have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
      have slot' := (grown.outside below (by simp)).trans slot
      simp only [pure_bind]
      refine Executes.pure ⟨cells.cons rfl ⟨r.loc, []⟩ w (by rw [root]; simp [notOwned])
        (by rw [partAt_root]; exact slot') (.inl whole) (.inl rfl) fun q c hc over => ?_, grown, ?_, ?_⟩
      · exact absurd over (tempAway r (by simp [tempLocs]) fresh below q c hc)
      · exact prepend _ (.inr (.inl ⟨by simp [tempLocs], rfl, .inl (.head _)⟩))
      · intro l mem
        simp only [tempLocs, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨_, .head _, by rw [root], rfl⟩
        · exact boundLater l mem _

end MojoGrimoire.Soundness
