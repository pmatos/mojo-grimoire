import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoire.Interp.RegisterArgs

/-!
A call reads the arguments that pass in registers before it binds them. That
changes nothing, and gives arguments of the same types: a struct that a place
of the caller held is now a value.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {outer : Env} {m : Machine} {parts : Bool}

/-- What a call passes for `as`: as many arguments, of the types of `params`, that name the same mutable cells
and the same temporaries. -/
structure Registered (prog : Program) (outer : Env) (store : Array Value) (params : List Param) (parts : Bool)
    (as as' : List Arg) : Prop where
  length : as'.length = as.length
  typed : ∀ prm a, (prm, a) ∈ params.zip as' → ArgAt prog outer store prm a parts
  places : argLocs params as' = argLocs params as
  temps : tempLocs as' = tempLocs as

/-- A type that passes in registers is no list. -/
theorem list_inMemory (u : Ty) : (Ty.list u == staticText || movesInRegisters prog (.list u)) = false := by
  simp [movesInRegisters, partsHave, staticText]

theorem goRegisters : ∀ {params : List Param} {as : List Arg}, (∀ prm ∈ params, prm.conv ≠ .out) →
    (∀ prm a, (prm, a) ∈ params.zip as → ArgAt prog outer m.store prm a parts) →
    Gives (registerArgs.go prog params as) m (Registered prog outer m.store params parts as)
  | [], as, _, typed => by
    rw [registerArgs.go]
    · exact .pure m ⟨rfl, typed, rfl, rfl⟩
    · simp
  | _ :: _, [], _, typed => by
    rw [registerArgs.go]
    · exact .pure m ⟨rfl, typed, rfl, rfl⟩
    · simp
  | prm :: prms, a :: as, noOut, typed => by
    have notOut : (prm.conv == .out) = false := by simpa using noOut prm (.head _)
    have here := typed prm a (.head _)
    have rest := goRegisters (params := prms) (as := as) (fun q hq => noOut q (.tail _ hq)) fun q b h => typed q b (.tail _ h)
    rw [registerArgs.go]
    simp only [notOut, Bool.false_and, Bool.false_eq_true, ite_false]
    have same (b : Arg) (at_ : ArgAt prog outer m.store prm b parts)
        (places : ∀ xs, argLocs (prm :: prms) (b :: xs) = argLocs (prm :: prms) (a :: xs))
        (temps : ∀ xs, tempLocs (b :: xs) = tempLocs (a :: xs)) :
        Gives (do return b :: (← registerArgs.go prog prms as)) m (Registered prog outer m.store (prm :: prms) parts (a :: as)) :=
      rest.bind fun xs done => .pure m ⟨by simp [done.length], fun q c h => by
          rcases List.mem_cons.mp h with e | h
          · cases e; exact at_
          · exact done.typed q c h,
        by
          rw [places]
          cases a <;> simp [argLocs, done.places],
        by
          rw [temps]
          cases a <;> simp [tempLocs, done.temps]⟩
    cases a with
    | value | temp | tempWith => exact same _ here (fun _ => rfl) fun _ => rfl
    | place r =>
      dsimp only
      split
      · rename_i moves
        simp only [Bool.and_eq_true, beq_iff_eq] at moves
        obtain ⟨read, moves⟩ := moves
        have writable : (prm.conv == .mutable) = false := by rw [read]; rfl
        rcases here with ⟨conv, _⟩ | ⟨kind, _, _, w, part, whole⟩ | ⟨_, _, _, u, ty, _⟩
        · rw [read] at conv; cases conv
        · rcases kind with ⟨_, S, ty⟩ | ⟨_, conv⟩
          · have at_ : ArgAt prog outer m.store prm (.value w) parts := .inr ⟨read, ⟨S, ty⟩, whole⟩
            rw [ty] at whole
            simp only [pure_bind]
            exact Gives.bind (q := (· = w)) ⟨w, rfl, readStructPart part whole⟩ fun v eq => by
              subst eq
              exact same _ at_ (fun _ => by simp [argLocs, writable]) fun _ => rfl
          · rw [read] at conv; cases conv
        · rw [ty, list_inMemory] at moves; cases moves
      · simp only [pure_bind]
        exact same _ here (fun _ => rfl) fun _ => rfl

/-- Reading the arguments that pass in registers changes nothing. -/
theorem registerArgs_gives {fd : FunDecl} {as : List Arg} (noOut : ∀ prm ∈ fd.params, prm.conv ≠ .out)
    (typed : ∀ prm a, (prm, a) ∈ fd.params.zip as → ArgAt prog outer m.store prm a parts) :
    Gives (registerArgs prog fd as) m (Registered prog outer m.store fd.params parts as) := by
  unfold registerArgs
  split
  · exact .pure m ⟨rfl, typed, rfl, rfl⟩
  · exact goRegisters noOut typed

/-- The receiver that an initializer fills stays the place it is. -/
theorem registerReceiver {fd : FunDecl} {t : Ty} {params : List Param} {r : Ref} {args : List Arg}
    (head : fd.params = ⟨.out, "self", t⟩ :: params) :
    registerArgs prog fd (.place r :: args) = (do return .place r :: (← registerArgs prog {fd with params} args)) := by
  unfold registerArgs
  split
  · rfl
  · rw [head, registerArgs.go]
    simp

end MojoGrimoire.Soundness
