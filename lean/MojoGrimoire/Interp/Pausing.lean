/-!
A computation that can pause. It changes a state, and ends with a value or
stops with a signal, as one part of a run does after another. Between two
parts it can pause: it then gives the state and what is left to do, which
goes on from whatever state it is given. So the state can be changed by
others while the computation is paused, which is how several threads take
turns (#2069). A computation that never pauses gives its result at once.
-/

namespace MojoGrimoire.Interp

/-- What a part of a run comes to: a value, a signal that stops the run, or
a pause with what is left to do. The state survives a signal, so that a
failed run still shows what it printed. -/
inductive Part (ε σ α : Type) where
  | done (a : α) (s : σ)
  | stopped (e : ε) (s : σ)
  | paused (s : σ) (rest : σ → Part ε σ α)

/-- A computation on the state `σ` that can pause, and that a signal of `ε`
can stop. -/
def Pausing (ε σ α : Type) : Type := σ → Part ε σ α

namespace Part

variable {ε σ α β γ : Type}

/-- Goes on with `f` once a value is there. -/
def bind (f : α → Pausing ε σ β) : Part ε σ α → Part ε σ β
  | .done a s => f a s
  | .stopped e s => .stopped e s
  | .paused s rest => .paused s fun s => bind f (rest s)

/-- Goes on with `h` once a signal is there. -/
def handle (h : ε → Pausing ε σ α) : Part ε σ α → Part ε σ α
  | .done a s => .done a s
  | .stopped e s => h e s
  | .paused s rest => .paused s fun s => handle h (rest s)

/-- The result when nothing else runs: each pause goes on at once. -/
def alone : Part ε σ α → Except ε α × σ
  | .done a s => (.ok a, s)
  | .stopped e s => (.error e, s)
  | .paused s rest => alone (rest s)

theorem bind_done (x : Part ε σ α) : x.bind (fun a s => .done a s) = x := by
  induction x with
  | done | stopped => rfl
  | paused s rest ih => exact congrArg (Part.paused s) (funext ih)

theorem bind_bind (f : α → Pausing ε σ β) (g : β → Pausing ε σ γ) (x : Part ε σ α) :
    (x.bind f).bind g = x.bind fun a s => (f a s).bind g := by
  induction x with
  | done | stopped => rfl
  | paused s rest ih => exact congrArg (Part.paused s) (funext ih)

end Part

namespace Pausing

variable {ε σ α β : Type}

/-- Gives a value and changes nothing. -/
@[always_inline, inline] protected def pure (a : α) : Pausing ε σ α := fun s => .done a s

/-- `x`, then `f` on its value. It is `Part.bind`, which only a pause needs
to call: for one that is done, `f` runs in its place. -/
@[always_inline, inline] protected def bind (x : Pausing ε σ α) (f : α → Pausing ε σ β) :
    Pausing ε σ β := fun s =>
  match x s with
  | .done a s => f a s
  | .stopped e s => .stopped e s
  | .paused s rest => (Part.paused s rest).bind f

theorem bind_eq (x : Pausing ε σ α) (f : α → Pausing ε σ β) (s : σ) :
    Pausing.bind x f s = (x s).bind f := by
  unfold Pausing.bind
  split <;> simp_all [Part.bind]

/-- `x`, and `h` on the signal that stops it, if one does. -/
@[always_inline, inline] protected def tryCatch (x : Pausing ε σ α) (h : ε → Pausing ε σ α) :
    Pausing ε σ α := fun s =>
  match x s with
  | .done a s => .done a s
  | .stopped e s => h e s
  | .paused s rest => (Part.paused s rest).handle h

/-- A computation that cannot pause, as one that can. -/
@[always_inline, inline] def ofStep (x : ExceptT ε (StateM σ) α) : Pausing ε σ α := fun s =>
  match x s with
  | (.ok a, s) => .done a s
  | (.error e, s) => .stopped e s

/-- Lets the others go on, and then goes on itself. -/
def pause : Pausing ε σ Unit := fun s => .paused s fun s => .done () s

/-- The result of `x` from the state `s` when nothing else runs. -/
def run (x : Pausing ε σ α) (s : σ) : Except ε α × σ := (x s).alone

@[always_inline] instance : Monad (Pausing ε σ) where
  pure := Pausing.pure
  bind := Pausing.bind
  map f x := Pausing.bind x fun a => Pausing.pure (f a)
  seqLeft x y := Pausing.bind x fun a => Pausing.bind (y ()) fun _ => Pausing.pure a
  seqRight x y := Pausing.bind x fun _ => y ()
  seq f x := Pausing.bind f fun f => Pausing.bind (x ()) fun a => Pausing.pure (f a)

instance : LawfulMonad (Pausing ε σ) := LawfulMonad.mk'
  (id_map := fun x => funext fun s => (bind_eq _ _ s).trans (Part.bind_done (x s)))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => funext fun s => by
    change Pausing.bind (Pausing.bind x f) g s = Pausing.bind x (fun a => Pausing.bind (f a) g) s
    rw [bind_eq, bind_eq, bind_eq, Part.bind_bind]
    exact congrArg (Part.bind · (x s)) (funext fun a => funext fun s => (bind_eq (f a) g s).symm))

@[always_inline] instance : MonadStateOf σ (Pausing ε σ) where
  get := fun s => .done s s
  set s := fun _ => .done () s
  modifyGet f := fun s => match f s with
    | (a, s) => .done a s

@[always_inline] instance : MonadExceptOf ε (Pausing ε σ) where
  throw e := fun s => .stopped e s
  tryCatch := Pausing.tryCatch

@[always_inline] instance : MonadLift (ExceptT ε (StateM σ)) (Pausing ε σ) := ⟨ofStep⟩

@[always_inline] instance : Coe (ExceptT ε (StateM σ) α) (Pausing ε σ α) := ⟨ofStep⟩

end Pausing

end MojoGrimoire.Interp
