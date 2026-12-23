import MojoGrimoireProofs.Soundness.FieldArguments

/-!
Restricting effects of a function to the arguments its caller passed
mutably. The bound environment contains full store paths, even when a
parameter names just a part of an enclosing borrow. The permission
seen by the caller is computed from its expressions and its own
environment, independently of the callee's parameter bindings.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {vars : List VarState} {env inner : Env} {base store : Array Value}
  {args : List Expr} {params : List Param}

/-- Every path that the body may change is a mutable argument in
the caller. In particular a fresh scalar copy cannot grant permission. -/
theorem FieldBindings.writable (bound : FieldBindings prog vars env base args params inner store)
    {r} (mem : r ∈ parameterWrites params inner) :
    r ∈ fieldWrites env args params ∧ ∃ c ∈ writtenCells env (fieldWrites env args params), c.2.ref.loc = r.loc := by
  obtain ⟨⟨p, b⟩, pair, atRef⟩ := List.mem_filterMap.mp mem
  by_cases writable : p.conv = .mutable <;> simp [writable] at atRef
  subst r
  rcases bound.sources p b pair with ⟨read, -⟩ | ⟨a, arg, origin, -⟩
  · rw [writable] at read
    cases read
  · exact origin.writable arg writable

/-- On return, among the caller's cells only mutable arguments can
have changed. For struct cells the bound applies to each path. -/
theorem FieldBindings.overwrites {last : Array Value}
    (bound : FieldBindings prog vars env base args params inner store)
    (each : ∀ p ∈ params, FieldParam prog p)
    (body : ConfinedTo (parameterWrites params inner) inner inner store last)
    (borrowed : Borrowed prog inner last) :
    OverwritesAt (fieldWrites env args params) (writtenCells env (fieldWrites env args params)) base last := by
  refine (body.overwrites_bound borrowed ((bound.grown.mono (by simp)).within (by simp))
    ?_ bound.cells.plain (fun _ mem => (bound.writable mem).2)).within
    fun r mem => ⟨r, (bound.writable mem).1, rfl, List.prefix_rfl⟩
  intro b mem
  obtain ⟨p, pair⟩ := exists_zip_of_mem bound.cells.length mem
  rcases bound.sources p b pair with ⟨_, high⟩ | ⟨a, arg, origin, typed⟩
  · exact .inl high
  rcases typed with ⟨writable, root, -, scalar⟩ | ⟨-, -, struct, -⟩ | ⟨read, _, _, u, ty, _⟩
  · obtain ⟨-, _, _, binding, -⟩ := bound.cells.cells p b pair
    refine .inr (.inl ⟨by rw [binding, writable]; rfl, root, (origin.writable arg writable).2, ?_⟩)
    rw [binding] at scalar ⊢
    exact scalar
  · exact .inr (.inr struct)
  · rcases each p (List.of_mem_zip pair).1 with ⟨⟨_, _, eq⟩ | ⟨_, eq⟩, -⟩ | ⟨_, eq | eq⟩ <;>
      simp [ty, read] at eq

end MojoGrimoire.Soundness
