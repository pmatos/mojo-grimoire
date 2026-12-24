import MojoGrimoireProofs.Soundness.ScalarArgs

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
  fun _ writable => ⟨⟨rfl, writable⟩, rfl, rfl⟩

/-- Keeping the type of a location changes no cell. -/
theorem noteRuns (loc : Nat) (t : Ty) (m : Machine) :
    Executes (noteArray loc t) m (fun _ store => store = m.store) := by
  intro depth writable
  unfold noteArray
  split <;> exact ⟨⟨rfl, writable⟩, rfl⟩

/-- A cell allocated for a value of a type is the next one too. -/
theorem allocAsRoot (t : Ty) (w : Value) (m : Machine) :
    Executes (allocAs t w) m (fun r store => r = ⟨m.store.size, []⟩ ∧ store = m.store.push w) :=
  (allocRoot w m).bind fun r s ⟨at_, stored⟩ => (noteRuns r.loc t s).bind fun _ _ same =>
    Executes.pure ⟨at_, same.trans stored⟩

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

end MojoGrimoire.Soundness
