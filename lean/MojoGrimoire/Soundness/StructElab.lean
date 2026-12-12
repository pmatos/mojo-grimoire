import MojoGrimoire.Check.EnvCases
import MojoGrimoire.Soundness.StructGrammar
import MojoGrimoire.Soundness.ScalarElab
import MojoGrimoire.Soundness.ListIndexElab

/-!
Elaboration leaves the expressions of the struct fragment as they are,
in a function that owns no slot to destroy. A read of a field of a struct
variable is a place of fields, with no index, so it has no temporary to
name and no value to destroy inside it. A construction, like a call of a
function of the fragment, returns a value, never a reference, and reads no
getter late.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporaries keeps a place of fields. -/
theorem tempPlace_fields (prog : Program) (env : TyEnv) (acc : Temps) {x : Name} :
    ∀ {p : Place} {steps : List Interp.Step}, fieldSteps p = some (x, steps) → tempPlace prog env acc p = (p, acc)
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp [tempPlace, tempPlace_fields prog env acc hq]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Elaborating a place of fields keeps it, and destroys nothing at it. -/
theorem elabPlace_fields (ctx : Ctx) (after : List Place) (defer : Bool) {x : Name} :
    ∀ {p : Place} {steps : List Interp.Step}, fieldSteps p = some (x, steps) → elabPlace ctx p after defer = (p, [])
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp [elabPlace, elabPlace_fields ctx after false hq]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Every call that the fragment admits returns a value, not a reference:
a call of a function, or a construction. -/
def NoOrigins (prog : Program) : Prop :=
  ∀ f sig, (structFree prog f = true ∨ constructs prog f = true) →
    Check.callSig prog f = .ok sig → sig.origin = none

/-- A construction of the fragment is no subscript read late. -/
theorem lateGetter_constructs {prog : Program} {f : Name} (h : constructs prog f = true) :
    Check.lateGetter prog f = false := by
  exact Check.lateGetter_of_none prog (calleeMethod_constructs h)

/-- A call of the fragment is no subscript read late. -/
theorem lateGetter_field {prog : Program} {f : Name} (h : structFree prog f = true ∨ constructs prog f = true) :
    Check.lateGetter prog f = false := by
  rcases h with h | h
  · exact lateGetter_free h
  · exact lateGetter_constructs h

/-- An argument of the fragment that is a call calls a function or
constructs a struct. -/
theorem opArg_call {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opArg prog P (.call f args) = true) :
    (structFree prog f = true ∨ constructs prog f = true) ∧ opActuals prog P args (borrowParams prog f) = true ∧
      (P.lookup f).isNone = true := by
  simp only [opArg] at h
  split at h
  · rename_i cons
    simp only [Bool.and_eq_true] at h
    exact ⟨.inr cons, h.1.2, h.1.1⟩
  · simp only [opExpr, Bool.and_eq_true] at h
    exact ⟨.inl h.1.2, h.2, h.1.1⟩

/-- No argument of the fragment is read late. -/
theorem opArg_not_late {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    lateValue prog e = false ∧ isGetter prog e = false := by
  cases e with
  | call f args => simp [lateValue, isGetter, lateGetter_field (opArg_call h).1]
  | _ => exact ⟨rfl, rfl⟩

/-- A place of the fragment is a variable, a field of a struct parameter,
or an element of a list variable at an index of the fragment. -/
theorem opArg_place {prog : Program} {P : List (Name × Ty)} {p : Place}
    (h : opArg prog P (.place p) = true) :
    (∃ x steps, fieldSteps p = some (x, steps)) ∨
    (∃ x i, p = .index (.var x) i ∧ opExpr prog P i = true) := by
  cases p with
  | var x => exact .inl ⟨x, [], rfl⟩
  | field q f =>
    obtain ⟨x, -, -, steps, -, hs, -⟩ := fieldRead_parts (by simpa [opArg, opExpr] using h)
    exact .inl ⟨x, steps, hs⟩
  | index q i =>
    cases q with
    | var x =>
      simp only [opArg, opExpr, Bool.and_eq_true] at h
      exact .inr ⟨x, i, rfl, h.2⟩
    | _ => simp [opArg, opExpr, fieldRead] at h
  | transferred q => simp [opArg, opExpr, fieldRead] at h

/-- The forms of an argument of the fragment: a literal, a place, a call
of a function or a construction with arguments of the
fragment, or an operator on expressions of the fragment. -/
theorem opArg_cases {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    (∃ n, e = .int n) ∨ (∃ b, e = .bool b) ∨ (∃ p, e = .place p) ∨
    (∃ f args, e = .call f args ∧ (structFree prog f = true ∨ constructs prog f = true) ∧
      opActuals prog P args (borrowParams prog f) = true) ∨
    (∃ op a, e = .unary op a ∧ opExpr prog P a = true) ∨
    (∃ op a b, e = .binary op a b ∧ opExpr prog P a = true ∧ opExpr prog P b = true) := by
  cases e with
  | int n => exact .inl ⟨n, rfl⟩
  | bool b => exact .inr (.inl ⟨b, rfl⟩)
  | place p => exact .inr (.inr (.inl ⟨p, rfl⟩))
  | call f args =>
    obtain ⟨callee, hargs, -⟩ := opArg_call h
    exact .inr (.inr (.inr (.inl ⟨f, args, rfl, callee, hargs⟩)))
  | unary op a =>
    exact .inr (.inr (.inr (.inr (.inl ⟨op, a, rfl, by simpa [opArg, opExpr] using h⟩))))
  | binary op a b =>
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inr (.inr ⟨op, a, b, rfl, h.1, h.2⟩))))
  | _ => simp [opArg, opExpr] at h

mutual
/-- An expression of the fragment contains no named temporary. -/
theorem opArg_noTemps {prog : Program} {P : List (Name × Ty)} : ∀ {e : Expr}, opArg prog P e = true → tempsIn e = []
  | .int _, _ | .bool _, _ | .place _, _ => rfl
  | .call _ _, h => opArgs_noTemps (opArg_call h).2.1
  | .unary _ a, h => by
    have ha : opExpr prog P a = true := by simpa [opArg, opExpr] using h
    change tempsIn a = []
    exact opArg_noTemps (opArg_of_expr ha)
  | .binary _ a b, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    simp [tempsIn, opArg_noTemps (opArg_of_expr h.1), opArg_noTemps (opArg_of_expr h.2)]
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .funRef _, h | .callValue .., h => by simp [opArg, opExpr] at h

/-- A list of arguments of the fragment contains no named temporary. -/
theorem opArgs_noTemps {prog : Program} {P : List (Name × Ty)} : ∀ {args params},
    opActuals prog P args params = true → tempsList args = []
  | [], _, _ => rfl
  | a :: args, _, h => by
    obtain ⟨ha | ha, tail⟩ := opActuals_cons h
    · simp [tempsList, opArg_noTemps ha, opArgs_noTemps tail]
    · obtain ⟨_, _, _, _, rfl, -⟩ := forwardPlace_parts ha
      simp [tempsList, tempsIn, opArgs_noTemps tail]
end

mutual
/-- Naming temporaries keeps an argument of the fragment. -/
theorem tempExpr_field {prog : Program} {P : List (Name × Ty)} (noOrigins : NoOrigins prog)
    (env : TyEnv) (acc : Temps) : (e : Expr) → opArg prog P e = true → tempExpr prog env acc e = (e, acc)
  | .call f args, h => by
    obtain ⟨callee, hargs, -⟩ := opArg_call h
    have ht := tempArgs_field noOrigins env acc args hargs
    cases hc : Check.callSig prog f with
    | error => simp [tempExpr, refCallee, hc, Except.toOption, ht, wrapLateGetters_nil]
    | ok sig =>
      have o := noOrigins f sig callee hc
      obtain ⟨self, params, result, origin, generic⟩ := sig
      simp only at o
      subst o
      simp [tempExpr, refCallee, hc, Except.toOption, ht, wrapLateGetters_nil]
  | .place p, h => by
    rcases opArg_place h with ⟨x, steps, path⟩ | ⟨x, i, rfl, hi⟩
    · simp [tempExpr, tempPlace_fields prog env acc path]
    · have index := tempExpr_field noOrigins env acc i (opArg_of_expr hi)
      simp [tempExpr, tempPlace_index (p := .var x) rfl index]
  | .unary op a, h => by
    have ha : opArg prog P a = true := opArg_of_expr (by simpa [opArg, opExpr] using h)
    simp [tempExpr, tempExpr_field noOrigins env acc a ha]
  | .binary op a b, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    simp [tempExpr, tempExpr_field noOrigins env acc a (opArg_of_expr h.1),
      tempExpr_field noOrigins env acc b (opArg_of_expr h.2)]
  | .int _, _ | .bool _, _ => rfl
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .funRef _, h | .callValue .., h => by simp [opArg, opExpr] at h

/-- Naming temporaries keeps the arguments of the fragment, passed to
parameters with no origin. -/
theorem tempArgs_field {prog : Program} {P : List (Name × Ty)} (noOrigins : NoOrigins prog)
    (env : TyEnv) (acc : Temps) : (args : List Expr) → ∀ {params}, opActuals prog P args params = true →
    tempArgs prog env [] acc args = (args, acc)
  | [], _, _ => rfl
  | a :: rest, _, h => by
    obtain ⟨ha | ha, tail⟩ := opActuals_cons h
    · simp [tempArgs, tempExpr_field noOrigins env acc a ha, wrapTemp,
        tempArgs_field noOrigins env acc rest tail]
    · obtain ⟨p, x, _, _, rfl, root, -⟩ := forwardPlace_parts ha
      obtain ⟨steps, path⟩ := fieldSteps_of_root root
      simp [tempArgs, tempExpr, tempPlace_fields prog env acc path, wrapTemp,
        tempArgs_field noOrigins env acc rest tail]
end

mutual
/-- With no owned slots to destroy, elaborating an argument of the
fragment keeps it. -/
theorem elabExpr_field (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = []) (top : Bool) :
    (e : Expr) → (after : List Place) → opArg ctx.prog P e = true → (elabExpr ctx top e after).out = e
  | .call f args, after, h => by
    obtain ⟨-, hargs, -⟩ := opArg_call h
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, diff,
      List.filter_nil, out_no_drops, elabOps_field ctx owned args _ [] hargs]
  | .place p, after, h => by
    rcases opArg_place h with ⟨x, steps, path⟩ | ⟨x, i, rfl, hi⟩
    · simp [elabExpr, elabPlace_fields ctx after false path]
    · have index := opArg_of_expr hi
      simp [elabExpr, elabPlace_index ctx owned (p := .var x) (by intro; rfl) (opArg_noTemps index)
        (fun a => elabExpr_field { ctx with owned := [], indexOwned := true } rfl true i a index) after false]
  | .unary op a, after, h => by
    have ha : opArg ctx.prog P a = true := opArg_of_expr (by simpa [opArg, opExpr] using h)
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      out_no_drops, elabExpr_field ctx owned false a _ ha]
  | .binary op a b, after, h => by
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    have ha := opArg_of_expr h.1
    have hb := opArg_of_expr h.2
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      (opArg_not_late ha).1, (opArg_not_late hb).1,
      (opArg_not_late ha).2, Bool.false_eq_true, ite_false]
    split <;> simp [diff, Elaborated.op, withDropsOf, out_no_drops,
      elabExpr_field ctx owned false a _ ha, elabExpr_field ctx owned false b _ hb]
  | .int _, _, _ | .bool _, _, _ => rfl
  | .str _, _, h | .transfer _, _, h | .copy _, _, h | .method .., _, h | .list .., _, h
  | .listInit .., _, h | .withDrops .., _, h | .temp .., _, h | .funRef _, _, h | .callValue .., _, h =>
    by simp [opArg, opExpr] at h

/-- With no owned slots to destroy, elaborating the arguments of the
fragment keeps them in order. -/
theorem elabOps_field (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = []) :
    (es : List Expr) → (after held : List Place) → ∀ {params}, opActuals ctx.prog P es params = true →
    (elabOps ctx es after held).out = es
  | [], _, _, _, _ => rfl
  | e :: rest, after, held, _, h => by
    obtain ⟨he, tail⟩ := opActuals_cons h
    rcases he with he | he
    case inr =>
      obtain ⟨p, x, _, _, rfl, root, -⟩ := forwardPlace_parts he
      obtain ⟨steps, path⟩ := fieldSteps_of_root root
      simp [elabOps, lateValue, isGetter, literalReads, wrapLiteral, elabExpr,
        MojoGrimoire.Check.union, elabPlace_fields ctx _ false path, elabOps_field ctx owned rest after held tail]
    clear h
    have hl : literalReads ctx e = [] := by
      cases e <;> simp_all [opArg, opExpr, literalReads]
    have hw : wrapLiteral e = false := by
      cases e <;> simp_all [opArg, opExpr, wrapLiteral]
    simp only [elabOps, (opArg_not_late he).1, (opArg_not_late he).2,
      Bool.false_eq_true, ite_false, hl, hw, MojoGrimoire.Check.union, List.filter_nil,
      List.append_nil, elabExpr_field ctx owned false e _ he,
      elabOps_field ctx owned rest after held tail]
end

/-- In a program of the fragment, every call it admits returns a value:
a function of the fragment has no origin, nor has a construction. -/
theorem OpFunctions.noOrigins {prog : Program} (fragment : OpFunctions prog) : NoOrigins prog := by
  intro f sig callee ok
  rcases callee with free | cons
  · obtain ⟨fd, c, rfl⟩ := fragment.signature free ok
    rw [Check.funSig_origin, Check.resultOut_none c.noOut]
    exact c.origin
  · obtain ⟨_, _, ⟨_, sig⟩ | ⟨_, _, _, sig⟩⟩ := constructSig cons <;>
      rw [sig] at ok <;> cases ok <;> rfl

/-- An expression of the fragment builds nothing in place: a call it
admits returns a value that needs no destruction, and its other
expressions are no copy. -/
theorem buildPlaces_field (ctx : Ctx) (fragment : OpFunctions ctx.prog) {P : List (Name × Ty)}
    (e : Expr) (h : opExpr ctx.prog P e = true) : buildPlaces ctx e = none := by
  cases e with
  | call f as =>
    have free : structFree ctx.prog f = true := by
      simp only [opExpr, Bool.and_eq_true] at h; exact h.1.2
    have drop : ∀ sig, Check.callSig ctx.prog f = .ok sig → needsDrop sig.result = false := by
      intro sig ok
      obtain ⟨fd, callee, rfl⟩ := fragment.signature free ok
      rcases fragment.result callee.mem with v | v | v <;>
        simp [Check.funSig_result, Check.resultOut_none callee.noOut, v, needsDrop]
    cases hc : Check.callSig ctx.prog f with
    | error => simp [buildPlaces, refCallee, hc, Except.toOption]
    | ok sig => simp [buildPlaces, refCallee, hc, Except.toOption, drop sig hc]
  | int _ | bool _ | place _ | unary _ _ | binary _ _ _ => simp [buildPlaces, refCallee]
  | str s => simp [opExpr] at h
  | transfer p => simp [opExpr] at h
  | copy p => simp [opExpr] at h
  | method p m as => simp [opExpr] at h
  | list t es => simp [opExpr] at h
  | listInit t es => simp [opExpr] at h
  | withDrops x pre early post => simp [opExpr] at h
  | temp x v => simp [opExpr] at h
  | funRef f => simp [opExpr] at h
  | callValue t c as => simp [opExpr] at h

/-- Assigning an expression of the fragment to a variable adds no
destruction for a call's result: such a call returns a value that needs
none. -/
theorem buildInPlace_field (ctx : Ctx) (fragment : OpFunctions ctx.prog) {P : List (Name × Ty)}
    (x : Name) (e : Expr) (h : opExpr ctx.prog P e = true) : buildInPlace ctx (.var x) e e = e := by
  simp [buildInPlace, buildPlaces_field ctx fragment e h]

/-- Naming temporaries leaves a print statement's arguments as they are,
including literal text. -/
theorem tempPrintArgs {prog : Program} {P : List (Name × Ty)} (noOrigins : NoOrigins prog)
    (env : TyEnv) (acc : Temps) (args : List Expr)
    (h : ∀ a ∈ args, opPrintExpr prog P a = true) :
    tempArgs prog env [] acc args = (args, acc) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih fun e mem => h e (.tail _ mem)
    rcases opPrintExpr_iff.mp (h a (.head _)) with ha | ⟨text, rfl⟩
    · simp [tempArgs, tempExpr_field noOrigins env acc a (opArg_of_expr ha), wrapTemp, tail]
    · simp [tempArgs, tempExpr, wrapTemp, tail]

/-- Elaborating a print statement keeps its scalar expressions and
string literals when no slots are owned. -/
theorem printOps_field (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = [])
    (args : List Expr) (after : List Place) (es : List Expr)
    (h : ∀ e ∈ es, opPrintExpr ctx.prog P e = true) : elabPrintOps ctx args after es = es := by
  induction es with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih fun e mem => h e (.tail _ mem)
    rcases opPrintExpr_iff.mp (h a (.head _)) with scalar | ⟨text, rfl⟩
    case inr => simp [elabPrintOps, isGetter, wrapLiteral, elabExpr, tail]
    have ha := opArg_of_expr scalar
    have hw : wrapLiteral a = false := by
      cases a <;> simp_all [opArg, opExpr, wrapLiteral]
    simp [elabPrintOps, (opArg_not_late ha).2, hw, tail,
      elabExpr_field ctx owned false a _ ha]

/-- An assignment of an expression of the fragment to a variable
elaborates to itself when the context owns no slots. -/
theorem assign_field (ctx : Ctx) (fragment : OpFunctions ctx.prog) {P : List (Name × Ty)}
    (owned : ctx.owned = []) (x : Name) (e : Expr) (after : List Place)
    (he : opExpr ctx.prog P e = true) : elabAssign ctx (.var x) e after = [.assign (.var x) e] := by
  have href := buildInPlace_field ctx fragment x e he
  obtain hs | hs := split_no_owned ctx owned (.var x) e e <;>
    simp [elabAssign, owned, elabPlace, elabExpr_field ctx owned true e _ (opArg_of_expr he), href, hs,
      diff, beforeStore, drops, dropsAfter, keptSlots, outerOnly]

/-- The value of a `return`, an expression of the fragment, elaborates to
itself when no slots are owned. -/
theorem elabReturn_field (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = []) (e : Expr)
    (h : opExpr ctx.prog P e = true) : elabReturn ctx e = e := by
  have ha := opArg_of_expr h
  match e with
  | .place p =>
    rcases opArg_place ha with ⟨x, steps, path⟩ | ⟨x, i, rfl, hi⟩
    · simp [elabReturn, elabPlace_fields ctx _ false path, owned, diff, outerOnly]
    · have hIndex := opArg_of_expr hi
      simp [elabReturn, owned, diff, outerOnly, elabPlace_index ctx owned (p := .var x) (by intro; rfl) (opArg_noTemps hIndex)
        (fun a => elabExpr_field { ctx with owned := [], indexOwned := true } rfl true i a hIndex)]
  | .int _ | .bool _ | .call .. | .unary .. | .binary .. =>
    simp [elabReturn, opKeep, directOf, locOperand, owned, diff, (opArg_not_late ha).2,
      (opArg_not_late ha).1, elabExpr_field ctx owned false _ _ ha]
  | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp ..
  | .funRef _ | .callValue .. =>
    simp [opExpr] at h

end MojoGrimoire.Soundness
