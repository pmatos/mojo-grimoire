import MojoGrimoire.Interp.Value

/-!
Following a path of fields, elements and list lengths into a value. The
interpreter's own paths may also lead through the bytes of a value read at
another type, or into the bytes of a text (`Value.follow`), which only a
program with addresses does. `Value.part` and `Value.put` leave those out:
where they reach a part, `Value.get` and `Value.set` reach the same.
-/

namespace MojoGrimoire.Interp

/-- The part of the value `v` that the path reaches through fields, elements
and list lengths alone. An absent value has every such part, each absent. -/
def Value.part (v : Value) : List Step → Option Value
  | [] => some v
  | .field f :: rest => match v with
    | .struct _ fs => (fs.lookup f).bind (·.part rest)
    | .uninit => Value.uninit.part rest
    | _ => Option.none
  | .listLength _ :: rest => match v with
    | .list es _ => (.int es.length : Value).part rest
    | .uninit => Value.uninit.part rest
    | _ => Option.none
  | .elem i :: rest => match v with
    | .list es _ => es[i]?.bind (·.part rest)
    | .uninit => Value.uninit.part rest
    | _ => Option.none
  | .bytes _ :: _ => Option.none

/-- Every part of an absent value is absent. -/
theorem Value.part_uninit {w : Value} : ∀ {p : List Step}, Value.uninit.part p = some w → w = .uninit
  | [], h => (Option.some.inj h).symm
  | .field _ :: p, h | .listLength _ :: p, h | .elem _ :: p, h => part_uninit (p := p) h
  | .bytes _ :: _, h => by cases h

/-- The part at a path that continues another is the part, at the rest of
the path, of the part the first leads to. -/
theorem Value.part_append : ∀ (v : Value) (p q : List Step), v.part (p ++ q) = (v.part p).bind (·.part q)
  | _, [], _ => rfl
  | v, .field f :: p, q => by
    cases v with
    | struct s fs =>
      simp only [List.cons_append, Value.part]
      cases fs.lookup f with
      | none => rfl
      | some c => exact part_append c p q
    | uninit => exact part_append .uninit p q
    | _ => rfl
  | v, .elem i :: p, q => by
    cases v with
    | list es =>
      simp only [List.cons_append, Value.part]
      cases es[i]? with
      | none => rfl
      | some c => exact part_append c p q
    | uninit => exact part_append .uninit p q
    | _ => rfl
  | v, .listLength _ :: p, q => by
    cases v with
    | list es => exact part_append _ p q
    | uninit => exact part_append .uninit p q
    | _ => rfl
  | _, .bytes _ :: _, _ => rfl

/-- A path that reaches a part leads through no bytes. -/
theorem Value.part_plain {w : Value} :
    ∀ {p : List Step} {v : Value}, v.part p = some w → p.any (· matches .bytes _) = false
  | [], _, _ => rfl
  | .field f :: p, v, h => by
    cases v with
    | struct s fs =>
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      exact part_plain (p := p) h
    | uninit => exact part_plain (p := p) h
    | _ => cases h
  | .listLength _ :: p, v, h => by
    cases v with
    | list | uninit => exact part_plain (p := p) h
    | _ => cases h
  | .elem i :: p, v, h => by
    cases v with
    | list es c =>
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      exact part_plain (p := p) h
    | uninit => exact part_plain (p := p) h
    | _ => cases h
  | .bytes _ :: _, _, h => by cases h

/-- A part reached through fields, elements and list lengths is the one that
the interpreter reaches. -/
theorem Value.follow_part {through : Value → Window → Option Value} {w : Value} :
    ∀ {p : List Step} {v : Value}, v.part p = some w → v.follow through p = some w
  | [], _, h => h
  | .field f :: p, v, h => by
    cases v with
    | struct s fs =>
      simp only [Value.part, Value.follow, Option.bind_eq_some_iff] at h ⊢
      exact h.imp fun _ ⟨look, rest⟩ => ⟨look, follow_part rest⟩
    | uninit => exact congrArg some (part_uninit (p := p) h).symm
    | _ => cases h
  | .listLength _ :: p, v, h => by
    cases v with
    | list es c => exact follow_part (p := p) h
    | uninit => exact congrArg some (part_uninit (p := p) h).symm
    | _ => cases h
  | .elem i :: p, v, h => by
    cases v with
    | list es c =>
      simp only [Value.part, Value.follow, Option.bind_eq_some_iff] at h ⊢
      exact h.imp fun _ ⟨look, rest⟩ => ⟨look, follow_part rest⟩
    | uninit => exact congrArg some (part_uninit (p := p) h).symm
    | _ => cases h
  | .bytes _ :: _, _, h => by cases h

theorem Value.part_get {p : List Step} {v w : Value} (h : v.part p = some w) : v.get p = some w :=
  follow_part h

/-- The value `v` with the part that the path reaches through fields and
elements replaced by `w`, if there is such a part. -/
def Value.put (v : Value) (path : List Step) (w : Value) : Option Value :=
  match path with
  | [] => some w
  | .field f :: rest => match v with
    | .struct s fs => do
      let old ← fs.lookup f
      let new ← old.put rest w
      pure (.struct s (fs.map fun (g, u) => if g == f then (g, new) else (g, u)))
    | _ => Option.none
  | .elem i :: rest => match v with
    | .list es cap => do
      let old ← es[i]?
      let new ← old.put rest w
      pure (.list (es.set i new) cap)
    | _ => Option.none
  | _ => Option.none

/-- A part replaced through fields and elements is replaced so by the
interpreter. -/
theorem Value.replace_put {through : Value → Window → List Step → Value → Option Value} {w : Value} :
    ∀ {p : List Step} {v v' : Value}, v.put p w = some v' → v.replace through p w = some v'
  | [], _, _, h => h
  | .field f :: p, v, v', h => by
    cases v with
    | struct s fs =>
      simp only [Value.put, Value.replace, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      exact h.imp fun _ ⟨look, h⟩ => ⟨look, h.imp fun _ ⟨rest, eq⟩ => ⟨replace_put rest, eq⟩⟩
    | _ => cases h
  | .elem i :: p, v, v', h => by
    cases v with
    | list es c =>
      simp only [Value.put, Value.replace, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      exact h.imp fun _ ⟨look, h⟩ => ⟨look, h.imp fun _ ⟨rest, eq⟩ => ⟨replace_put rest, eq⟩⟩
    | _ => cases h
  | .listLength _ :: _, _, _, h => by cases h
  | .bytes _ :: _, _, _, h => by cases h

theorem Value.put_set {p : List Step} {v v' w : Value} (h : v.put p w = some v') : v.set p w = some v' :=
  replace_put h

/-! The equations of `Value.get` and `Value.set` for the paths that every program follows. -/

theorem Value.get_nil {v : Value} : v.get [] = some v := rfl

theorem Value.get_field {v : Value} {f : Core.Name} {rest : List Step} : v.get (.field f :: rest) = match v with
    | .struct _ fs => (fs.lookup f).bind (·.get rest)
    | .uninit => some .uninit
    | _ => Option.none := rfl

theorem Value.get_length {v : Value} {b : Bool} {rest : List Step} : v.get (.listLength b :: rest) = match v with
    | .list es _ => (.int es.length : Value).get rest
    | .uninit => some .uninit
    | _ => Option.none := rfl

theorem Value.get_elem {v : Value} {i : Nat} {rest : List Step} : v.get (.elem i :: rest) = match v with
    | .list es _ => es[i]?.bind (·.get rest)
    | .string text => (textByte text i).bind (·.get rest)
    | .uninit => some .uninit
    | _ => Option.none := rfl

theorem Value.get_bytes {v : Value} {w : Window} {rest : List Step} :
    v.get (.bytes w :: rest) = (v.throughWindow w).bind (·.get rest) := rfl

theorem Value.set_nil {v w : Value} : v.set [] w = some w := rfl

theorem Value.set_field {v w : Value} {f : Core.Name} {rest : List Step} : v.set (.field f :: rest) w = match v with
    | .struct s fs => do
      let old ← fs.lookup f
      let new ← old.set rest w
      pure (.struct s (fs.map fun (g, u) => if g == f then (g, new) else (g, u)))
    | _ => Option.none := rfl

theorem Value.set_elem {v w : Value} {i : Nat} {rest : List Step} : v.set (.elem i :: rest) w = match v with
    | .list es cap => do
      let old ← es[i]?
      let new ← old.set rest w
      pure (.list (es.set i new) cap)
    | .string text => do
      guard rest.isEmpty
      pure (.string (← replaceByte text i w))
    | _ => Option.none := rfl

end MojoGrimoire.Interp
