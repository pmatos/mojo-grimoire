import MojoGrimoire.Soundness.StructElab

/-! Naming and destruction preserve the list values of the shared
fragment: a literal of scalar elements, or a method on a list of scalars
with an ordinary argument. Element assignment preserves the scalar index
and value when the scope owns nothing that needs a drop. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- A list local found in elaboration's type environment still has a
scalar element type. An absent name provides no method signature. -/
def ListLocalTypes (L : List Name) (env : TyEnv) : Prop :=
  ∀ x ∈ L, ∀ t, env.lookup x = some t → ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)

/-- A declaration preserves the types of known list locals if its own
type is a list of scalars when its name is a list name. -/
theorem ListLocalTypes.bind {L : List Name} {env : TyEnv} {x : Name} {t : Ty}
    (types : ListLocalTypes L env) (localList : x ∈ L → ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)) :
    ListLocalTypes L ((x, t) :: env) := by
  intro y member ty found
  by_cases name : y = x
  · subst y
    have same : t = ty := by simpa [List.lookup] using found
    exact same ▸ localList member
  · have other : env.lookup y = some ty := by simp [List.lookup, beq_eq_false_iff_ne.mpr name] at found; exact found
    exact types y member ty other

/-- A list mutation's signature has no reference origin, and its result
is a scalar value or None. -/
theorem listMethodSig_plain {prog : Program} {env : TyEnv} {x name : Name} {args : List Expr}
    {L : List Name} {sig : Check.Signature} {passed : List Expr} (locals : ListLocalTypes L env)
    (inL : x ∈ L) (method : name = "append" ∨ name = "pop")
    (known : refCallee prog env (.method (.var x) name args) = some (sig, passed)) :
    sig.origin = none ∧ needsDrop sig.result = false := by
  cases found : env.lookup x with
  | none => simp [refCallee, placeTyOf, found] at known
  | some t =>
    obtain ⟨u, rfl, elem⟩ := locals x inL t found
    simp only [refCallee, placeTyOf, found, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at known
    obtain ⟨got, hit, rfl, _⟩ := known
    have plain : Check.methodSig prog (.list u) name args.length = .ok got := by
      cases h : Check.methodSig prog (.list u) name args.length with
      | error => simp [h, Except.toOption] at hit
      | ok sg =>
        simp only [h, Except.toOption, Option.some.injEq] at hit
        rw [hit]
    rcases method with rfl | rfl
    · have eq : got = ⟨some ⟨.mutable, "self", .list u⟩, [⟨.owned, "value", u⟩], .noneType, none, false⟩ :=
        (Except.ok.inj plain).symm
      rw [eq]
      exact ⟨rfl, rfl⟩
    · cases args with
      | nil =>
        have eq : got = ⟨some ⟨.mutable, "self", .list u⟩, [], u, none, true⟩ := (Except.ok.inj plain).symm
        rw [eq]
        exact ⟨rfl, by rcases elem with rfl | rfl <;> rfl⟩
      | cons _ _ =>
        have eq : got = ⟨some ⟨.mutable, "self", .list u⟩, [⟨.read, "i", .int⟩], u, none, true⟩ :=
          (Except.ok.inj plain).symm
        rw [eq]
        exact ⟨rfl, by rcases elem with rfl | rfl <;> rfl⟩

/-- A method call with no reference origin needs no named temporary
when its list receiver is a plain variable and its operands need none. -/
theorem tempExpr_listMethod {prog : Program} {env : TyEnv} {L : List Name} {P : List (Name × Ty)}
    {x name : Name} {args : List Expr} (noOrigins : NoOrigins prog) (locals : ListLocalTypes L env)
    (inL : x ∈ L) (method : name = "append" ∨ name = "pop") (argsOk : opArgs prog P args = true) (acc : Temps) :
    tempExpr prog env acc (.method (.var x) name args) = (.method (.var x) name args, acc) := by
  have operands := tempArgs_field noOrigins env acc args argsOk
  cases sig : refCallee prog env (.method (.var x) name args) with
  | none => simp [tempExpr, sig, tempPlace, operands, wrapLateGetters_nil]
  | some pair =>
    obtain ⟨sg, as⟩ := pair
    have none := (listMethodSig_plain locals inL method sig).1
    obtain ⟨self, params, t, os, generic⟩ := sg
    dsimp only at none
    subst os
    simp [tempExpr, sig, tempPlace, operands, wrapLateGetters_nil]

/-- A plain variable receiver is never consumed by a method call. -/
theorem consumedSlot_var (ctx : Ctx) (x name : Name) (n : Nat) (partsOnly : Bool) :
    consumedSlot ctx (.var x) name n partsOnly = [] := by
  dsimp only [consumedSlot]
  generalize (placeTyOf ctx.prog ctx.env (.var x)).bind
    (fun t => (Check.methodSig ctx.prog t name n).toOption.bind (·.self)) = self
  cases self <;> rfl

/-- A list method of an ordinary variable elaborates its scalar
operands and keeps its syntax in a scope that needs no destruction. -/
theorem elabExpr_listMethod (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = [])
    (top : Bool) (x name : Name) (args : List Expr) (after : List Place) (argsOk : opArgs ctx.prog P args = true) :
    (elabExpr ctx top (.method (.var x) name args) after).out = .method (.var x) name args := by
  simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, consumedSlot_var,
    diff, List.filter_nil, elabPlace, out_no_drops, elabOps_field ctx owned args _ [] argsOk]

/-- A scalar list method builds no value in place: its result needs no
destruction. -/
theorem buildPlaces_listMethod (ctx : Ctx) {L : List Name} (locals : ListLocalTypes L ctx.env)
    (x name : Name) (args : List Expr) (inL : x ∈ L) (method : name = "append" ∨ name = "pop") :
    buildPlaces ctx (.method (.var x) name args) = none := by
  cases found : refCallee ctx.prog ctx.env (.method (.var x) name args) with
  | none => simp [buildPlaces, found]
  | some pair =>
    obtain ⟨sig, passed⟩ := pair
    have drop := (listMethodSig_plain locals inL method found).2
    simp [buildPlaces, found, drop]

end MojoGrimoire.Soundness

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- On entry to a function, list names do not belong to its parameters. -/
theorem listLocalTypes_params {L : List Name} (params : List Param)
    (fresh : ∀ prm ∈ params, prm.name ∉ L) :
    ListLocalTypes L (params.map fun prm => (prm.name, prm.ty)) := by
  intro x list t present
  obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp present
  have named : (x, t) ∈ params.map fun prm => (prm.name, prm.ty) := by
    rw [split]
    simp
  obtain ⟨prm, here, equal⟩ := List.mem_map.mp named
  have same : prm.name = x := congrArg Prod.fst equal
  exact False.elim (fresh prm here (by rwa [same]))

/-- The suffix's type environment keeps the list-local classification
after a statement that introduces no reference binding. -/
theorem ListLocalTypes.scopeAfter {L : List Name} {env : TyEnv} (types : ListLocalTypes L env)
    (prog : Program) (slots : Slots) (s : Stmt)
    (refs : ∀ x e, s = .refDecl x e → x ∉ L)
    (declares : ∀ x t init, s = .decl x t init → x ∈ L → ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)) :
    ListLocalTypes L (Elab.scopeAfter prog slots env s).2 := by
  cases s with
  | decl x t init => exact types.bind (declares x t init rfl)
  | refDecl x e =>
    simp only [Elab.scopeAfter]
    split
    · exact types.bind fun inL => absurd inL (refs x e rfl)
    · exact types
  | _ => exact types

end MojoGrimoire.Soundness

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporary origins preserves a literal whose elements are
expressions of the fragment. -/
theorem tempExpr_listLiteral {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (env : TyEnv) (acc : Temps) (t : Ty) (es : List Expr) (h : ∀ e ∈ es, opExpr prog P e = true) :
    tempExpr prog env acc (.list t es) = (.list t es, acc) := by
  have args : opArgs prog P es = true := (opArgs_eq_all prog P es).trans
    (List.all_eq_true.mpr fun e mem => opArg_of_expr (h e mem))
  simp [tempExpr, tempArgs_field fragment.noOrigins env acc es args]

/-- With no owned slots to destroy, elaborating a literal of a list type
whose elements are expressions of the fragment keeps its syntax. -/
theorem elabExpr_listLiteral {P : List (Name × Ty)} (ctx : Ctx) (owned : ctx.owned = [])
    (top : Bool) (u : Ty) (es : List Expr) (after : List Place) (h : ∀ e ∈ es, opExpr ctx.prog P e = true) :
    (elabExpr ctx top (.list (.list u) es) after).out = .list (.list u) es := by
  have args : opArgs ctx.prog P es = true := (opArgs_eq_all ctx.prog P es).trans
    (List.all_eq_true.mpr fun e mem => opArg_of_expr (h e mem))
  simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, out_no_drops,
    elabOps_field ctx owned es _ [] args, reduceCtorEq, beq_iff_eq, ite_false]

end MojoGrimoire.Soundness

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- An assignment whose place and value elaborate to themselves, and
whose value builds nothing in place, is unchanged when there is no
destruction to schedule. -/
theorem elabAssign_noDrops (ctx : Ctx) (owned : ctx.owned = []) (p : Place) (e : Expr)
    (after : List Place) (place : ∀ live late, elabPlace { ctx with indexOwned := true } p live late = (p, []))
    (value : ∀ live, (elabExpr ctx true e live).out = e)
    (build : buildPlaces ctx e = none) :
    elabAssign ctx p e after = [.assign p e] := by
  simp only [owned] at place
  obtain hs | hs := split_no_owned ctx owned p e e <;>
    simp [elabAssign, owned, place, value, buildInPlace, build, hs, diff, beforeStore, drops,
      dropsAfter, keptSlots]

/-- Naming temporaries keeps an assignment to an element, since its
scalar index and value carry no temporary borrow. -/
theorem tempStmt_listElementAssign {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (env : TyEnv) (k : Nat) (x : Name) (i e : Expr)
    (index : opExpr prog P i = true) (value : opExpr prog P e = true) :
    tempStmt prog env k (.assign (.index (.var x) i) e) = ([.assign (.index (.var x) i) e], k) := by
  have ip := tempExpr_field fragment.noOrigins env (k, []) i (opArg_of_expr index)
  have ep := tempExpr_field fragment.noOrigins env (k, []) e (opArg_of_expr value)
  simp [tempStmt, tempPlace, ip, ep, withTemps, tempDecls]

/-- A list-element assignment's fixed index has the same syntax after
elaboration of the place and scalar value. -/
theorem elabStmt_listElementAssign (ctx : Ctx) (fragment : OpFunctions ctx.prog) {P : List (Name × Ty)}
    (owned : ctx.owned = []) (x : Name) (i e : Expr) (after : List Place)
    (index : opExpr ctx.prog P i = true) (value : opExpr ctx.prog P e = true) :
    elabStmt ctx (.assign (.index (.var x) i) e) after = [.assign (.index (.var x) i) e] := by
  have indexOwned : ({ ctx with indexOwned := true } : Ctx).owned = [] := owned
  exact elabAssign_noDrops ctx owned (.index (.var x) i) e after
    (elabPlace_index _ indexOwned (by intro; rfl) (opArg_noTemps (opArg_of_expr index))
      (fun a => elabExpr_field _ indexOwned true i a (opArg_of_expr index)))
    (fun a => elabExpr_field ctx owned true e a (opArg_of_expr value)) (buildPlaces_field ctx fragment e value)

/-- Elaborating a list literal assigned to a whole local leaves the
literal and its destination unchanged. -/
theorem elabStmt_listLiteralAssign (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = [])
    (x : Name) (u : Ty) (es : List Expr) (after : List Place)
    (exprs : ∀ e ∈ es, opExpr ctx.prog P e = true) :
    elabStmt ctx (.assign (.var x) (.list (.list u) es)) after = [.assign (.var x) (.list (.list u) es)] := by
  exact elabAssign_noDrops ctx owned (.var x) (.list (.list u) es) after (by intros; rfl)
    (fun a => elabExpr_listLiteral ctx owned true u es a exprs) (by simp [buildPlaces, refCallee])

/-- Elaborating an assignment of a scalar list method result neither
adds a temporary nor schedules destruction of the old scalar. -/
theorem elabStmt_listMethodAssign (ctx : Ctx) {L : List Name} {P : List (Name × Ty)}
    (owned : ctx.owned = []) (locals : ListLocalTypes L ctx.env) (target x name : Name) (args : List Expr)
    (after : List Place) (inL : x ∈ L) (method : name = "append" ∨ name = "pop")
    (argsOk : opArgs ctx.prog P args = true) :
    let stmt := Stmt.assign (.var target) (.method (.var x) name args)
    elabStmt ctx stmt after = [stmt] := by
  exact elabAssign_noDrops ctx owned (.var target) (.method (.var x) name args) after (by intros; rfl)
    (fun a => elabExpr_listMethod ctx owned true x name args a argsOk)
    (buildPlaces_listMethod ctx locals x name args inL method)

end MojoGrimoire.Soundness
