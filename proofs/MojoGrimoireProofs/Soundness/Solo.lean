import MojoGrimoire.Interp.AtEnd

/-!
Runs of a program with one thread. The interpreter can pause a thread so that others take their turns; the proofs are
about programs that make no thread, and show that these never pause.
-/

namespace MojoGrimoire.Interp

/-- What a part of a run comes to when there is one thread, which has no other to pause for. A pause counts as a call of
`exit`, which no program of the fragments makes: a run that is proved to end otherwise never pauses. -/
def Part.solo {α : Type} : Part Signal Machine α → Except Signal α × Machine
  | .done a s => (.ok a, s)
  | .stopped e s => (.error e, s)
  | .paused s _ => (.error (.error (.exited 0)), s)

/-- What `x` gives from the machine `m` when there is one thread. -/
def Pausing.solo {α : Type} (x : Pausing Signal Machine α) (m : Machine) :
    Except Signal α × Machine := (x m).solo

/-- A program with the system `y` gave the C library no function to call at its end. -/
def NothingLeft (y : Option Core.System) : Prop := (y.map (·.foreign.atEnd)).getD [] = []

/-- After an error that ends the program at once the C library calls no function. -/
theorem finishRun_broken (prog : Core.Program) (fuel n : Nat) {r : Except Signal Result × Machine} (broken : endsInOrder r.1 = false) :
    finishRun prog fuel (n + 1) r = r := by
  simp [finishRun, broken]

/-- Nothing is noted of an access before there is a second thread. -/
theorem noteAccess_alone {m : Machine} (races : m.threads.races = none) (r : Ref) (k : AccessKind) (header : Bool) :
    noteAccess r k header m = (.ok (), m) := by
  unfold noteAccess
  simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, StateT.get, Functor.map, StateT.map, races, pure, ExceptT.pure, StateT.pure]

/-- A thread that is proved to end otherwise than by a pause does not pause, and is the whole run. -/
theorem runThreads_solo {prog : Core.Program} {fuel : Nat} {x : EvalM Result} {m : Machine} (raisedAt : m.raisedAt = none)
    (deferred : m.deferred = []) (races : m.threads.races = none) (ends : (x.solo m).1 ≠ .error (.error (.exited 0))) :
    runThreads prog fuel x m = x.solo m := by
  have alone : ∀ m' rest, x m ≠ .paused m' rest := fun m' rest h => ends (by unfold Pausing.solo; rw [h]; rfl)
  rw [runThreads_alone prog fuel x m raisedAt deferred races alone]
  unfold Pausing.solo Pausing.run
  cases h : x m with
  | done | stopped => rfl
  | paused m' rest => exact absurd h (alone m' rest)

end MojoGrimoire.Interp
