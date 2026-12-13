import MojoGrimoire.Soundness.FieldArguments

/-!
Restricting effects of a function to the arguments its caller passed
mutably. The bound environment contains full store paths, even when a
parameter names just a part of an enclosing borrow. The permission
seen by the caller is computed from its expressions and its own
environment, independently of the callee's parameter bindings.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Only mutable parameters grant permission to write through a binding. -/
def parameterWrites (params : List Param) (inner : Env) : List Ref :=
  (params.zip inner).filterMap fun (p, b) => if p.conv == .mutable then some b.2.ref else none

/-- The caller's exact destinations. A field chain starts at the part
bound to its variable. Copies and read-only borrows add no destination. -/
def fieldWrites (env : Env) (args : List Expr) (params : List Param) : List Ref :=
  (args.zip params).filterMap fun (a, p) => do
    guard (p.conv == .mutable)
    let .place q := a | none
    let (x, steps) ← fieldSteps q
    let b ← env.lookup x
    return ⟨b.ref.loc, b.ref.path ++ steps⟩

/-- The caller's cells containing the mutable arguments. The path
restriction on struct cells is additional to this cell restriction. -/
def writtenCells (env : Env) (writes : List Ref) : Env :=
  env.filter fun b => writes.any fun r => b.2.ref.loc == r.loc

/-- Parameters of a field call can also include scalar copies for
owned variables. Only borrowed parameters can authorize a write. -/
def BodyParam (prog : Program) (p : Param) : Prop :=
  FieldParam prog p ∨ p.conv = .owned ∧ (p.ty = .int ∨ p.ty = .bool)

/-- Parameters of these ordinary calls take one of the two
borrowing modes or an owned scalar copy. -/
theorem BodyParam.mode {prog p} (param : BodyParam prog p) :
    p.conv = .read ∨ p.conv = .owned ∨ p.conv = .mutable := by
  rcases param with field | ⟨own, -⟩
  · exact field.mode.imp_right Or.inr
  · exact .inr (.inl own)

theorem BodyParam.noOut {prog p} (param : BodyParam prog p) : p.conv ≠ .out := by
  rcases param.mode with h | h | h <;> simp [h]

variable {temps : List Nat} {prog : Program} {vars : List VarState} {env inner : Env} {base store : Array Value}
  {args : List Expr} {params : List Param}

/-- A mutable binding denotes exactly the caller's path, starting
from a variable the caller has permission to change. -/
theorem FieldOrigin.writable {a p r} (origin : FieldOrigin prog vars env (a, p) r)
    (pair : (a, p) ∈ args.zip params) (writable : p.conv = .mutable) :
    r ∈ fieldWrites env args params ∧ ∃ c ∈ writtenCells env (fieldWrites env args params), c.2.ref.loc = r.loc := by
  cases origin with
  | @direct q prm v root steps path found access lookup mode borrow change =>
    have mem : (⟨root.loc, root.path ++ steps⟩ : Ref) ∈ fieldWrites env args params := by
      exact List.mem_filterMap.mpr ⟨_, pair, by simp [writable, path, lookup, partBinding, guard]⟩
    refine ⟨mem, _, List.mem_filter.mpr ⟨lookup_mem lookup, List.any_eq_true.mpr ⟨_, mem, ?_⟩⟩, rfl⟩
    exact beq_self_eq_true _

/-- Every path that the body may change is a mutable argument in
the caller. In particular a fresh scalar copy cannot grant permission. -/
theorem FieldBindings.writable (bound : FieldBindings prog vars env base args params inner store temps)
    {r} (mem : r ∈ parameterWrites params inner) :
    r ∈ fieldWrites env args params ∧ ∃ c ∈ writtenCells env (fieldWrites env args params), c.2.ref.loc = r.loc := by
  obtain ⟨⟨p, b⟩, pair, atRef⟩ := List.mem_filterMap.mp mem
  by_cases writable : p.conv = .mutable <;> simp [writable] at atRef
  subst r
  rcases bound.sources p b pair with ⟨read, -⟩ | ⟨a, arg, origin, -⟩
  · exact absurd writable read
  · exact origin.writable arg writable

/-- On return, among the caller's cells only mutable arguments can
have changed. For struct cells the bound applies to each path. -/
theorem FieldBindings.overwrites {last : Array Value}
    (bound : FieldBindings prog vars env base args params inner store temps)
    (each : ∀ p ∈ params, BodyParam prog p)
    (body : ConfinedTo (parameterWrites params inner) inner inner store last)
    (borrowed : Borrowed prog inner last) :
    OverwritesAt (fieldWrites env args params) (writtenCells env (fieldWrites env args params)) base last := by
  refine (body.overwrites_bound borrowed ((bound.grown.mono (by simp)).within (by simp))
    ?_ bound.cells.plain (fun _ mem => (bound.writable mem).2)).within
    fun r mem => ⟨r, (bound.writable mem).1, rfl, List.prefix_rfl⟩
  intro b mem
  obtain ⟨p, pair⟩ := exists_zip_of_mem bound.cells.length mem
  rcases bound.sources p b pair with ⟨_, high⟩ | ⟨a, arg, origin, typed⟩
  · rcases high with high | ⟨-, root⟩
    · exact .inl high
    · exact .inr (.inr root)
  rcases typed with ⟨writable, root, -, scalar⟩ | ⟨-, -, struct, -⟩ | ⟨read, _, _, u, ty, _⟩
  · obtain ⟨-, _, _, binding, -⟩ := bound.cells.cells p b pair
    refine .inr (.inl ⟨by rw [binding, writable]; rfl, root, (origin.writable arg writable).2, ?_⟩)
    rw [binding] at scalar ⊢
    exact scalar
  · exact .inr (.inr struct)
  · rcases each p (List.of_mem_zip pair).1 with (⟨⟨_, _, eq⟩ | ⟨_, eq⟩, -⟩ | ⟨_, eq | eq⟩) | ⟨_, eq | eq⟩ <;>
      simp [ty, read] at eq

end MojoGrimoire.Soundness
