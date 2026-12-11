import MojoGrimoire.Soundness.ScalarArgs

/-!
Binding the parameters of a function with scalar parameters to the
arguments of a call. A `read` or a `var` parameter gets a new cell of its
own, past every cell of the caller, holding the value passed; a `mut`
parameter gets the caller's own cell, which holds a scalar of its type,
and a `read` struct parameter the cell of the temporary passed to it.
When the cells the call passes to its `mut` parameters are distinct, the
cells of two parameters overlap, as the body's frame states it, only when
both are `read`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The cells that the arguments `as` pass by reference, in order. -/
def argLocs : List Arg → List Nat
  | .place r :: as => r.loc :: argLocs as
  | _ :: as => argLocs as
  | [] => []

/-- The cells of the temporaries that the arguments `as` pass, in order. -/
def tempLocs : List Arg → List Nat
  | .temp r :: as => r.loc :: tempLocs as
  | .tempBack _ r :: as => r.loc :: tempLocs as
  | _ :: as => tempLocs as
  | [] => []

/-- Reading evaluated arguments passes by reference the cells they did. -/
theorem argLocs_map (store : Array Value) :
    ∀ ps : List Pending, argLocs (ps.map (pendingValue store)) = placeLocs ps
  | [] => rfl
  | p :: ps => by
    rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp [argLocs, placeLocs, pendingValue, argLocs_map store ps]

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

/-- Binding scalar parameters to arguments of their types gives each a
cell, which another parameter's cell overlaps only when both are `read`:
a new one, past every cell of the store it starts from,
for a value, the caller's cell of the variable passed `mut`, which
holds a scalar of the parameter's type, or the cell of the temporary
passed to a `read` struct parameter. -/
theorem bindParams_scalar {prog : Program} {outer : Env} (fuel : Nat) :
    ∀ {params : List Param} {as : List Arg} (m : Machine),
    (∀ prm ∈ params, prm.conv ≠ .out) →
    as.length = params.length → (∀ prm a, (prm, a) ∈ params.zip as → ArgAt prog outer m.store prm a) →
    (argLocs as).Nodup → (tempLocs as).Nodup → (∀ l ∈ tempLocs as, l ∉ argLocs as) →
    Executes (bindParams prog fuel params as) m (fun env store => ParamCells prog params store env ∧
      Overwrites [] m.store store ∧ (∀ b ∈ env, m.store.size ≤ b.2.ref.loc ∨
        (b.2.ref.loc ∈ argLocs as ∧ b.2.owned = false ∧ (∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) ∧
          ∃ w, m.store[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨
        (b.2.ref.loc ∈ tempLocs as ∧ b.2.owned = false)) ∧
      ∀ l ∈ tempLocs as, ∃ b ∈ env, b.2.ref.loc = l ∧ b.2.owned = false)
  | [], [], m, _, _, _, _, _, _ =>
    Executes.pure ⟨ParamCells.nil _ _, Overwrites.refl _ _, by simp, by simp [tempLocs]⟩
  | [], _ :: _, _, _, length, _, _, _, _ | _ :: _, [], _, _, length, _, _, _, _ => by simp at length
  | prm :: prms, a :: as, m, noOut, length, typed, distinct, tempDistinct, apartTemps => by
    have notOut : (prm.conv == .out) = false := by
      have absent := noOut prm (by simp)
      cases hc : prm.conv <;> first | rfl | exact absurd hc absent
    have here := typed prm a (by simp)
    have restDistinct : (argLocs as).Nodup := by
      rcases a with _ | _ | _ | _ <;> simp only [argLocs] at distinct <;>
        first | exact distinct | exact (List.nodup_cons.mp distinct).2
    have restTemps : (tempLocs as).Nodup := by
      rcases a with _ | _ | _ | _ <;> simp only [tempLocs] at tempDistinct <;>
        first | exact tempDistinct | exact (List.nodup_cons.mp tempDistinct).2
    have restApart : ∀ l ∈ tempLocs as, l ∉ argLocs as := fun l mem inArgs => by
      rcases a with _ | _ | _ | _ <;>
        exact apartTemps l (by simp [tempLocs, mem]) (by simp [argLocs, inArgs])
    have later (b : Name × Binding) (mem : b.2.ref.loc ∈ argLocs as) : b.2.ref.loc ∈ argLocs (a :: as) := by
      rcases a with _ | _ | _ | _ <;> simp [argLocs, mem]
    have laterTemp (b : Name × Binding) (mem : b.2.ref.loc ∈ tempLocs as) :
        b.2.ref.loc ∈ tempLocs (a :: as) := by
      rcases a with _ | _ | _ | _ <;> simp [tempLocs, mem]
    rw [bindParams]
    simp only [notOut, Bool.false_eq_true, ↓reduceIte]
    apply (bindParams_scalar fuel m (fun q mem => noOut q (by simp [mem])) (by simpa using length)
      (fun q b mem => typed q b (List.mem_cons_of_mem _ mem)) restDistinct restTemps restApart).bind
    rintro rest state ⟨cells, grown, past, bound⟩
    have boundLater (l) (mem : l ∈ tempLocs as) (b : Name × Binding) :
        ∃ c ∈ b :: rest, c.2.ref.loc = l ∧ c.2.owned = false := by
      obtain ⟨c, hc, eq, owned⟩ := bound l mem
      exact ⟨c, .tail _ hc, eq, owned⟩
    have restLocs (b) (mem : b ∈ rest) : b.2.ref.loc < state.store.size := by
      obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length mem
      obtain ⟨-, loc, w, binding, slot, -⟩ := cells.cells q b hq
      rw [binding]
      exact (getElem?_eq_some_iff.mp slot).choose
    have widen (b) (mem : b ∈ rest) : m.store.size ≤ b.2.ref.loc ∨
        (b.2.ref.loc ∈ argLocs (a :: as) ∧ b.2.owned = false ∧ (∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) ∧
          ∃ w, m.store[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨
        (b.2.ref.loc ∈ tempLocs (a :: as) ∧ b.2.owned = false) := by
      rcases past b mem with high | ⟨inArgs, rest⟩ | ⟨inTemps, owned⟩
      · exact .inl high
      · exact .inr (.inl ⟨later b inArgs, rest⟩)
      · exact .inr (.inr ⟨laterTemp b inTemps, owned⟩)
    cases a with
    | value v =>
      apply (allocRoot v.narrow state).bind
      rintro _ last ⟨rfl, pushed⟩
      refine Executes.pure ⟨⟨by simpa using cells.length, fun q b mem => ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · exact ⟨rfl, _, v.narrow, rfl, by simp [pushed], .scalar here.narrow⟩
        · obtain ⟨name, loc, w, binding, slot, typed⟩ := cells.cells q b mem
          refine ⟨name, loc, w, binding, ?_, typed⟩
          have ne := Nat.ne_of_lt (getElem?_eq_some_iff.mp slot).choose
          rw [pushed, Array.getElem?_push]
          simp [ne, slot]
      · refine cells.apart.cons _ fun b mem => ?_
        have := restLocs b mem
        simp only
        omega
      · rw [pushed]
        exact grown.trans (Overwrites.push _ _ _)
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl grown.size
        · exact widen b mem
      · exact fun l mem => boundLater l (by simpa [tempLocs] using mem) _
    | place r =>
      obtain ⟨conv, path, named, w, slot, hw⟩ := here
      obtain ⟨w', slot', hw'⟩ := grown.scalar slot hw
      have notOut : (prm.conv == .out) = false := by simp [conv]
      have notOwned : (prm.conv == .owned) = false := by simp [conv]
      have root : r = ⟨r.loc, []⟩ := by cases r; simp_all
      have fresh : r.loc ∉ argLocs as := (List.nodup_cons.mp distinct).1
      have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
      rw [root]
      apply ((readRoot slot' hw' false).bindExec (Executes.pure (a := ()) (m := state)
        (post := fun _ store => store = state.store) rfl)).bind
      intro _ last same
      simp only [pure_bind]
      refine Executes.pure ?_
      rw [same]
      refine ⟨⟨by simpa using cells.length, fun q b mem => ?_, ?_⟩, grown, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · exact ⟨rfl, r.loc, w', by simp [notOwned], slot', .scalar hw'⟩
        · exact cells.cells q b mem
      · refine cells.apart.cons _ fun b mem => ?_
        rcases past b mem with high | ⟨inArgs, -⟩ | ⟨inTemps, -⟩
        · simp only
          omega
        · exact fun eq => fresh (by simpa [← eq] using inArgs)
        · exact fun eq => apartTemps _ inTemps (by simp [argLocs, ← eq])
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr (.inl ⟨by simp [argLocs], by simp [notOwned], named, w, slot, hw⟩)
        · exact widen b mem
      · exact fun l mem => boundLater l (by simpa [tempLocs] using mem) _
    | tempBack base r =>
      obtain ⟨conv, path, w, slot, typed⟩ := here
      have notOwned : (prm.conv == .owned) = false := by simp [conv]
      have root : r = ⟨r.loc, []⟩ := by cases r; simp_all
      have fresh : r.loc ∉ tempLocs as := (List.nodup_cons.mp tempDistinct).1
      have notArg : r.loc ∉ argLocs as := fun inArgs => apartTemps r.loc (by simp [tempLocs]) (by simpa [argLocs] using inArgs)
      have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
      have slot' : state.store[r.loc]? = some w := by
        rcases grown.cells r.loc below with same | ⟨⟨c, mem, -⟩, -⟩
        · exact same.trans slot
        · simp at mem
      simp only [pure_bind]
      refine Executes.pure ⟨⟨by simpa using cells.length, fun q b mem => ?_, ?_⟩, grown, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · exact ⟨rfl, r.loc, w, by rw [root]; simp [notOwned], slot', .scalar typed⟩
        · exact cells.cells q b mem
      · refine cells.apart.cons _ fun b mem => ?_
        rcases past b mem with high | ⟨inArgs, -⟩ | ⟨inTemps, -⟩
        · simp only
          omega
        · exact fun eq => notArg (by simpa [← eq] using inArgs)
        · exact fun eq => fresh (by simpa [← eq] using inTemps)
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr (.inr ⟨by simp [tempLocs], rfl⟩)
        · exact widen b mem
      · intro l mem
        simp only [tempLocs, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨_, .head _, rfl, rfl⟩
        · exact boundLater l mem _
    | temp r =>
      obtain ⟨conv, path, -, w, slot, whole⟩ := here
      have notOwned : (prm.conv == .owned) = false := by simp [conv]
      have root : r = ⟨r.loc, []⟩ := by cases r; simp_all
      have fresh : r.loc ∉ tempLocs as := (List.nodup_cons.mp tempDistinct).1
      have notArg : r.loc ∉ argLocs as := fun inArgs => apartTemps r.loc (by simp [tempLocs]) (by simpa [argLocs] using inArgs)
      have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
      have slot' : state.store[r.loc]? = some w := by
        rcases grown.cells r.loc below with same | ⟨⟨c, mem, -⟩, -⟩
        · exact same.trans slot
        · simp at mem
      simp only [pure_bind]
      refine Executes.pure ⟨⟨by simpa using cells.length, fun q b mem => ?_, ?_⟩, grown, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · exact ⟨rfl, r.loc, w, by rw [root]; simp [notOwned], slot', whole⟩
        · exact cells.cells q b mem
      · refine cells.apart.cons _ fun b mem => ?_
        rcases past b mem with high | ⟨inArgs, -⟩ | ⟨inTemps, -⟩
        · simp only
          omega
        · exact fun eq => notArg (by simpa [← eq] using inArgs)
        · exact fun eq => fresh (by simpa [← eq] using inTemps)
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr (.inr ⟨by simp [tempLocs], rfl⟩)
        · exact widen b mem
      · intro l mem
        simp only [tempLocs, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨_, .head _, rfl, rfl⟩
        · exact boundLater l mem _

end MojoGrimoire.Soundness
