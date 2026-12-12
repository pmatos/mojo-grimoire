import MojoGrimoire.Soundness.ScalarArgs

/-!
A scalar passed by value gets a fresh cell. A mutable scalar uses the
caller's own cell. A read-only struct borrows a temporary or a part of
a struct cell in the caller's store. A read-only list uses its caller's
whole list cell. When mutable cells are distinct
and temporaries are fresh and distinct, two parameters can overlap only
when both are read-only.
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

/-- Where a bound parameter lives, relative to the store just before
binding. It is freshly allocated, passed mutable, a temporary, or a
read-only borrow of a list or part of a struct in the caller's store. -/
def BoundCell (outer : Env) (store : Array Value) (params : List Param) (args : List Arg)
    (prm : Param) (b : Name × Binding) : Prop :=
  store.size ≤ b.2.ref.loc ∨
    (b.2.ref.loc ∈ argLocs params args ∧ b.2.owned = false ∧ b.2.ref.path = [] ∧
      ∃ w, store[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨
    (b.2.ref.loc ∈ tempLocs args ∧ b.2.owned = false) ∨
    (prm.conv = .read ∧ (StructRoot store b.2.ref ∨
      ∃ u es, prm.ty = .list u ∧ store[b.2.ref.loc]? = some (.list es)) ∧
      ∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc)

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

/-- A mutable scalar and a borrowed struct cannot occupy the same cell. -/
theorem ScalarValue.ne_struct {t : Ty} {v : Value} (h : ScalarValue t v) {s fs} :
    v ≠ .struct s fs := by
  cases h <;> simp

/-- Binding scalar, read-only list and read-only struct parameters gives each a complete
value of its type. Two parameters may overlap only when both are read-only.
Each temporary is bound at the root and remains borrowed. -/
theorem bindParams_scalar {prog : Program} {outer : Env} (fuel : Nat) :
    ∀ {params : List Param} {as : List Arg} (m : Machine),
    (∀ prm ∈ params, prm.conv ≠ .out) →
    as.length = params.length → (∀ prm a, (prm, a) ∈ params.zip as → ArgAt prog outer m.store prm a) →
    (argLocs params as).Nodup → (tempLocs as).Nodup →
    (∀ l ∈ tempLocs as, l ∉ argLocs params as) →
    (∀ l ∈ tempLocs as, ∀ b ∈ outer, b.2.ref.loc ≠ l) →
    Executes (bindParams prog fuel params as) m (fun env store => ParamCells prog params store env ∧
      Overwrites [] m.store store ∧ (∀ q b, (q, b) ∈ params.zip env → BoundCell outer m.store params as q b) ∧
      ∀ l ∈ tempLocs as, ∃ b ∈ env, b.2.ref = ⟨l, []⟩ ∧ b.2.owned = false)
  | [], [], m, _, _, _, _, _, _, _ =>
    Executes.pure ⟨ParamCells.nil _ _, Overwrites.refl _ _, by simp, by simp [tempLocs]⟩
  | [], _ :: _, _, _, length, _, _, _, _, _ | _ :: _, [], _, _, length, _, _, _, _, _ => by simp at length
  | prm :: prms, a :: as, m, noOut, length, typed, distinct, tempDistinct, apartTemps, outside => by
    have notOut : (prm.conv == .out) = false := by
      have absent := noOut prm (by simp)
      cases hc : prm.conv <;> first | rfl | exact absurd hc absent
    have here := typed prm a (by simp)
    have split : argLocs (prm :: prms) (a :: as) = argLocs [prm] [a] ++ argLocs prms as := by
      cases a <;> first | rfl | simp [argLocs]; split <;> rfl
    have later (l) (mem : l ∈ argLocs prms as) : l ∈ argLocs (prm :: prms) (a :: as) := by
      rw [split]; exact List.mem_append_right _ mem
    have restDistinct : (argLocs prms as).Nodup := (List.nodup_append.mp (split ▸ distinct)).2.1
    have restTemps : (tempLocs as).Nodup := by
      rcases a with _ | _ | _ | _ <;> simp only [tempLocs] at tempDistinct <;>
        first | exact tempDistinct | exact (List.nodup_cons.mp tempDistinct).2
    have laterTemp (l) (mem : l ∈ tempLocs as) : l ∈ tempLocs (a :: as) := by
      cases a <;> simp [tempLocs, mem]
    have restApart : ∀ l ∈ tempLocs as, l ∉ argLocs prms as :=
      fun l mem inArgs => apartTemps l (laterTemp l mem) (later l inArgs)
    rw [bindParams]
    simp only [notOut, Bool.false_eq_true, ↓reduceIte]
    apply (bindParams_scalar fuel m (fun q mem => noOut q (by simp [mem])) (by simpa using length)
      (fun q b mem => typed q b (List.mem_cons_of_mem _ mem)) restDistinct restTemps restApart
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
        BoundCell outer m.store (prm :: prms) (a :: as) q b := by
      rcases past q b mem with high | ⟨inArgs, rest⟩ | ⟨inTemps, owned⟩ | read
      · exact .inl high
      · exact .inr (.inl ⟨later _ inArgs, rest⟩)
      · exact .inr (.inr (.inl ⟨laterTemp _ inTemps, owned⟩))
      · exact .inr (.inr (.inr read))
    have prepend (b) (first : BoundCell outer m.store (prm :: prms) (a :: as) prm b) :
        ∀ q c, (q, c) ∈ (prm :: prms).zip (b :: rest) →
          BoundCell outer m.store (prm :: prms) (a :: as) q c := by
      intro q c mem
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact first
      · exact widen q c mem
    have tempAway (r : Ref) (mem : r.loc ∈ tempLocs (a :: as)) (fresh : r.loc ∉ tempLocs as)
        (below : r.loc < m.store.size) : ∀ q c, (q, c) ∈ prms.zip rest → ¬ Overlaps r c.2.ref := by
      intro q c hc over
      have eq := over.1
      rcases past q c hc with high | ⟨inArgs, -⟩ | ⟨inTemps, -⟩ | ⟨-, -, d, hd, same⟩
      · omega
      · exact apartTemps _ mem (later _ (eq.symm ▸ inArgs))
      · exact fresh (eq.symm ▸ inTemps)
      · exact outside _ mem d hd (same.trans eq.symm)
    have readOverlap (r : Ref) (conv : prm.conv = .read)
        (named : ∃ d ∈ outer, d.2.ref.loc = r.loc)
        {w : Value} (slot : m.store[r.loc]? = some w) (notScalar : ∀ t, ¬ ScalarValue t w) :
        ∀ q c, (q, c) ∈ prms.zip rest → Overlaps r c.2.ref → prm.conv = .read ∧ q.conv = .read := by
      intro q c hc over
      have eq := over.1
      rcases past q c hc with high | ⟨-, -, -, v, old, scalar⟩ | ⟨inTemps, -⟩ | ⟨read, -⟩
      · have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
        omega
      · rw [← eq, slot] at old
        cases old
        exact (notScalar _ scalar).elim
      · obtain ⟨d, hd, same⟩ := named
        exact absurd (same.trans eq) (outside _ (laterTemp _ inTemps) d hd)
      · exact ⟨conv, read⟩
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
      · exact prepend _ (.inl grown.size)
      · exact fun l mem => boundLater l (by simpa [tempLocs] using mem) _
    | place r =>
      rcases here with ⟨conv, path, _, w, slot, hw⟩ | ⟨conv, ⟨S, hS⟩, named, ⟨s, fs, root⟩, w, part, whole⟩ |
        ⟨conv, path, ⟨d, hd, sameRef, -⟩, u, ty, es, slot, typed⟩
      · obtain ⟨w', slot', hw'⟩ := grown.scalar slot hw
        have notOwned : (prm.conv == .owned) = false := by simp [conv]
        have top : r = ⟨r.loc, []⟩ := congrArg (Ref.mk r.loc) path
        have fresh : r.loc ∉ argLocs prms as := by
          simpa [argLocs, conv, List.nodup_cons, restDistinct] using distinct
        have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
        rw [top]
        apply ((readRoot slot' hw' false).bind
          (f := fun _ => pure ()) (ReadOnly.pure () state)).bindExec
        simp only [pure_bind]
        refine Executes.pure ?_
        refine ⟨cells.cons rfl ⟨r.loc, []⟩ w' rfl (by rw [partAt_root]; exact slot')
          (.inl (.scalar hw')) (.inl rfl) fun q c hc over => ?_, grown, ?_, ?_⟩
        · have eq : r.loc = c.2.ref.loc := over.1
          rcases past q c hc with high | ⟨inArgs, -⟩ | ⟨inTemps, -⟩ | ⟨-, ⟨s, fs, held⟩ | ⟨_, _, _, held⟩, -⟩
          · omega
          · exact absurd (eq.symm ▸ inArgs) fresh
          · exact absurd (by simp [argLocs, conv, ← eq] : c.2.ref.loc ∈ argLocs (prm :: prms) (.place r :: as))
              (apartTemps _ inTemps)
          · rw [← eq, slot] at held
            exact (hw.ne_struct (Option.some.inj held)).elim
          · rw [← eq, slot] at held
            cases held
            generalize prm.ty = t at hw
            cases hw
        · exact prepend _ (.inr (.inl ⟨by simp [argLocs, conv], by simp [notOwned], rfl, w, slot, hw⟩))
        · exact fun l mem => boundLater l (by simpa [tempLocs] using mem) _
      · have below : r.loc < m.store.size := partAt_lt part
        have kept := grown.outside below (by simp)
        have held : partAt state.store r = some w := by simpa only [partAt, kept] using part
        apply ((readStructPart held (hS ▸ whole)).bind
          (f := fun _ => pure ()) (ReadOnly.pure () state)).bindExec
        simp only [pure_bind]
        refine Executes.pure ?_
        refine ⟨cells.cons rfl r w rfl held (.inl whole) (.inr ⟨⟨S, hS⟩, s, fs, kept.trans root⟩)
          (readOverlap r conv named root (by intro t h; cases h)), grown,
          prepend _ (.inr (.inr (.inr ⟨conv, .inl ⟨s, fs, root⟩, named⟩))), ?_⟩
        exact fun l mem => boundLater l (by simpa [tempLocs] using mem) _
      · have top : r = ⟨r.loc, []⟩ := congrArg (Ref.mk r.loc) path
        rw [top]
        have held := grown.list slot
        apply ((readListRoot held).bind
          (f := fun _ => pure ()) (ReadOnly.pure () state)).bindExec
        simp only [pure_bind]
        refine Executes.pure ?_
        have named : d.2.ref.loc = r.loc := by rw [sameRef]
        refine ⟨cells.cons rfl ⟨r.loc, []⟩ (.list es) rfl (by rw [partAt_root]; exact held)
          (typed.param prog) (.inl rfl)
          (readOverlap ⟨r.loc, []⟩ conv ⟨d, hd, named⟩ slot (by intro t h; cases h)), grown,
          prepend _ (.inr (.inr (.inr ⟨conv, .inr ⟨u, es, ty, slot⟩, d, hd, named⟩))), ?_⟩
        exact fun l mem => boundLater l (by simpa [tempLocs] using mem) _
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
      · exact prepend _ (.inr (.inr (.inl ⟨by simp [tempLocs], rfl⟩)))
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
      · exact prepend _ (.inr (.inr (.inl ⟨by simp [tempLocs], rfl⟩)))
      · intro l mem
        simp only [tempLocs, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨_, .head _, by rw [root], rfl⟩
        · exact boundLater l mem _

end MojoGrimoire.Soundness
