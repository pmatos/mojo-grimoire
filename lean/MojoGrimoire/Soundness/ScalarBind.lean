import MojoGrimoire.Soundness.ScalarArgs

/-!
Binding the parameters of a function with scalar parameters to the
arguments of a call. A `read` or a `var` parameter gets a new cell of its
own, past every cell of the caller, holding the value passed; a `mut`
parameter gets the caller's own cell, which holds a scalar of its type.
The cells of distinct parameters are apart when the call passes distinct
variables to its `mut` parameters.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The cells that the arguments `as` pass by reference, in order. -/
def argLocs : List Arg → List Nat
  | .place r :: as => r.loc :: argLocs as
  | _ :: as => argLocs as
  | [] => []

/-- Reading evaluated arguments passes by reference the cells they did. -/
theorem argLocs_map (store : Array Value) :
    ∀ ps : List Pending, argLocs (ps.map (pendingValue store)) = placeLocs ps
  | [] => rfl
  | p :: ps => by
    rcases p with (_ | _ | _) | _ | _ | _ | _ <;> simp [argLocs, placeLocs, pendingValue, argLocs_map store ps]

/-- A list without repeats keeps none under a map that is injective on it. -/
theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => .nil
  | a :: l, inj, d => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun mem => ?_, nodup_map_on (fun x hx y hy => inj x (.tail _ hx) y (.tail _ hy))
      (List.nodup_cons.mp d).2⟩
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
    have same := inj b (.tail _ hb) a (.head _) eq
    subst same
    exact (List.nodup_cons.mp d).1 hb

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

/-- The root of a cell that holds a complete scalar can be read, with or
without the elements of a list, at every depth without changing the
machine. -/
theorem readRootAny {m : Machine} {loc : Nat} {t w} (slot : m.store[loc]? = some w)
    (typed : ScalarValue t w) (elements : Bool) : ReadOnly (readRef ⟨loc, []⟩ elements) m w := by
  intro depth
  left
  have state : (get : EvalM Machine) {m with depth} = (.ok {m with depth}, {m with depth}) := rfl
  have access : (inspectRef ⟨loc, []⟩).run {m with depth} = (.ok w, {m with depth}) := by
    simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.get]
    rfl
  change inspectRef ⟨loc, []⟩ {m with depth} = _ at access
  simp [readRef, bind, ExceptT.bind, StateT.bind, access, ExceptT.bindCont]
  cases typed <;> cases elements <;> rfl

/-- Binding scalar parameters to arguments of their types gives each a
cell of its own: a new one, past every cell of the store it starts from,
for a value, or the caller's cell of the variable passed `mut`, which
holds a scalar of the parameter's type. -/
theorem bindParams_scalar {outer : Env} : ∀ {params : List Param} {as : List Arg} (m : Machine),
    as.length = params.length → (∀ prm a, (prm, a) ∈ params.zip as → ArgAt outer m.store prm a) →
    (argLocs as).Nodup →
    Executes (bindParams params as) m (fun env store => ParamCells params store env ∧
      Overwrites outer m.store store ∧ ∀ b ∈ env, m.store.size ≤ b.2.ref.loc ∨
        (b.2.ref.loc ∈ argLocs as ∧ b.2.owned = false ∧ (∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) ∧
          ∃ w, m.store[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w))
  | [], [], m, _, _, _ => Executes.pure ⟨ParamCells.nil _, Overwrites.refl _ _, by simp⟩
  | [], _ :: _, _, length, _, _ | _ :: _, [], _, length, _, _ => by simp at length
  | prm :: prms, a :: as, m, length, typed, distinct => by
    have here := typed prm a (by simp)
    have restDistinct : (argLocs as).Nodup := by
      rcases a with _ | _ | _ <;> simp only [argLocs] at distinct <;>
        first | exact distinct | exact (List.nodup_cons.mp distinct).2
    have later (b : Name × Binding) (mem : b.2.ref.loc ∈ argLocs as) : b.2.ref.loc ∈ argLocs (a :: as) := by
      rcases a with _ | _ | _ <;> simp [argLocs, mem]
    rw [bindParams]
    apply (bindParams_scalar m (by simpa using length)
      (fun q b mem => typed q b (List.mem_cons_of_mem _ mem)) restDistinct).bind
    rintro rest state ⟨cells, grown, past⟩
    have restLocs (b) (mem : b ∈ rest) : b.2.ref.loc < state.store.size := by
      obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length mem
      obtain ⟨-, loc, w, binding, slot, -⟩ := cells.cells q b hq
      rw [binding]
      exact (getElem?_eq_some_iff.mp slot).choose
    have widen (b) (mem : b ∈ rest) : m.store.size ≤ b.2.ref.loc ∨
        (b.2.ref.loc ∈ argLocs (a :: as) ∧ b.2.owned = false ∧ (∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) ∧
          ∃ w, m.store[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) := by
      rcases past b mem with high | ⟨inArgs, rest⟩
      · exact .inl high
      · exact .inr ⟨later b inArgs, rest⟩
    cases a with
    | value v =>
      apply (allocRoot v state).bind
      rintro _ last ⟨rfl, pushed⟩
      refine Executes.pure ⟨⟨by simpa using cells.length, fun q b mem => ?_, ?_⟩, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · exact ⟨rfl, _, v, rfl, by simp [pushed], here⟩
        · obtain ⟨name, loc, w, binding, slot, typed⟩ := cells.cells q b mem
          refine ⟨name, loc, w, binding, ?_, typed⟩
          have ne := Nat.ne_of_lt (getElem?_eq_some_iff.mp slot).choose
          rw [pushed, Array.getElem?_push]
          simp [ne, slot]
      · refine List.pairwise_cons.mpr ⟨fun b mem => ?_, cells.apart⟩
        have := restLocs b mem
        simp only
        omega
      · rw [pushed]
        exact grown.trans (Overwrites.push _ _ _)
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl grown.size
        · exact widen b mem
    | place r =>
      obtain ⟨conv, path, named, w, slot, hw⟩ := here
      obtain ⟨w', slot', hw'⟩ := grown.scalar slot hw
      have notOut : (prm.conv == .out) = false := by simp [conv]
      have notOwned : (prm.conv == .owned) = false := by simp [conv]
      have root : r = ⟨r.loc, []⟩ := by cases r; simp_all
      have fresh : r.loc ∉ argLocs as := (List.nodup_cons.mp distinct).1
      have below : r.loc < m.store.size := (getElem?_eq_some_iff.mp slot).choose
      simp only [notOut]
      rw [root]
      apply ((readRootAny slot' hw' false).bindExec (Executes.pure (a := ()) (m := state)
        (post := fun _ store => store = state.store) rfl)).bind
      intro _ last same
      simp only [pure_bind]
      refine Executes.pure ?_
      rw [same]
      refine ⟨⟨by simpa using cells.length, fun q b mem => ?_, ?_⟩, grown, ?_⟩
      · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · exact ⟨rfl, r.loc, w', by simp [notOwned], slot', hw'⟩
        · exact cells.cells q b mem
      · refine List.pairwise_cons.mpr ⟨fun b mem => ?_, cells.apart⟩
        rcases past b mem with high | ⟨inArgs, -⟩
        · simp only
          omega
        · exact fun eq => fresh (by simpa [← eq] using inArgs)
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr ⟨by simp [argLocs], rfl, named, w, slot, hw⟩
        · exact widen b mem
    | temp r => exact here.elim

end MojoGrimoire.Soundness
