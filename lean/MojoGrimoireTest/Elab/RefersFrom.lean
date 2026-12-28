import MojoGrimoire.Elab.Program

/-!
The cost of finding what a `ref` variable may refer into (#971), in a scope
with many variables and `ref` variables. `scanned` counts the search as it
is defined, which reads the whole scope again for each variable of it. The
search that `bindsRef` uses (`refersFromCounted`) reads the scope twice, and at each
variable the entries for the references that the bound expression names.
-/

namespace MojoGrimoireTest.Elab.RefersFrom

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

/-- `refersFrom` for an `e` that is no field, with the entries of `env` that it reads. -/
private def scanned (env : TyEnv) (r : Name) (e : Expr) : Counted TyEnv :=
  let into := Counted.filter (fun b =>
    if b.1.startsWith "&" then ⟨false, 0⟩
    else ⟨(b.1 :: refsInto env (.var b.1)).any (exprMentions · e != 0), env.length⟩) env
  ⟨into.value.map fun b => ("&&" ++ b.1, .struct r), into.work⟩

private theorem scanned_value (env : TyEnv) (r x : Name) :
    (scanned env r (.place (.var x))).value = refersFrom env r (.place (.var x)) := by
  simp only [scanned, refersFrom, Counted.filter_value]
  have go (env' : TyEnv) :
      ((env'.filter fun b => (if b.1.startsWith "&" then (⟨false, 0⟩ : Counted Bool)
          else ⟨(b.1 :: refsInto env (.var b.1)).any (exprMentions · (.place (.var x)) != 0), env.length⟩).value).map
            fun b => ("&&" ++ b.1, Ty.struct r)) =
        env'.filterMap fun (y, _) =>
          if !y.startsWith "&" && (y :: refsInto env (.var y)).any (exprMentions · (.place (.var x)) != 0)
          then some ("&&" ++ y, .struct r) else none := by
    induction env' with
    | nil => rfl
    | cons b env' ih =>
      simp only [List.filter_cons, List.filterMap_cons, ← ih]
      cases b.1.startsWith "&" <;> simp <;> split <;> simp_all
  exact go env

private def prog : Program := { structs := [], funs := [] }

/-- `var vI = I` for each `I < n`, then `ref rI = vI` for each. -/
private def bindings (n : Nat) : List Stmt :=
  (List.range n).map (fun i => .decl s!"v{i}" .int (some (.int i))) ++
    (List.range n).map fun i => .refDecl s!"r{i}" (.place (.var s!"v{i}"))

/-- The scope after `b`. -/
private def scope (b : List Stmt) (prog : Program := prog) : TyEnv := b.foldl (bindsAfter prog) []

-- What the two searches find, for a reference to a variable, to another reference, to a field and to a part
-- of a variable that a reference to a field may refer into.
private def h : Place := .var "h"
private def holder : StructDecl :=
  { name := "H", fields := [("t", .int)], copying := .none, fieldwiseInit := true, init := none, deinit := none,
    methods := [] }
private def env := scope [.decl "h" (.struct "H") none, .decl "k" .int none, .refDecl "t" (.place (.field h "t")),
  .refDecl "r" (.place h), .refDecl "q" (.place (.var "r"))]
  { structs := [holder], funs := [] }
private def found (e : Expr) := (refersFromCounted env "z" e).value.map (·.1)
#guard found (.place (.var "k")) == ["&&k"]
#guard found (.place (.var "q")) == ["&&q", "&&r", "&&h"]
#guard found (.place (.var "t")) == ["&&t", "&&h"]
#guard found (.place (.field h "t")) == ["&&h.t"]
#guard found (.place (.field (.var "r") "t")) == ["&&r", "&&h"]
#guard found (.call "f" [.place (.var "k"), .place (.var "t")]) == ["&&t", "&&k", "&&h"]
#guard found (.int 0) == []

/-- The work of one more binding in a scope of `n` variables and `n` references. -/
private def once (find : TyEnv → Name → Expr → Counted TyEnv) (n : Nat) : Nat :=
  (find (scope (bindings n)) "r" (.place (.var "v0"))).work

/-- The work of all the bindings of the block `bindings n`. -/
private def whole (find : TyEnv → Name → Expr → Counted TyEnv) (n : Nat) : Nat :=
  ((bindings n).foldl (fun (env, work) s =>
    (bindsAfter prog env s, work + match s with | .refDecl x e => (find env x e).work | _ => 0)) ([], 0)).2

/-- Fails unless twice the size multiplies the work of the old search by at least `old`, and that of
the new one by less than `new`. -/
private def scaling (name : String) (cost : (TyEnv → Name → Expr → Counted TyEnv) → Nat → Nat) (n old new : Nat) :
    IO Unit := do
  let (a, b) := (cost scanned n, cost scanned (2 * n))
  let (c, d) := (cost refersFromCounted n, cost refersFromCounted (2 * n))
  unless a * old ≤ b && c > 0 && d < c * new && d < b do
    throw (IO.userError s!"{name}: old {a} → {b}, new {c} → {d}")

#eval do
  scaling "one binding" once 100 3 3
  scaling "a block of bindings" whole 50 7 5

end MojoGrimoireTest.Elab.RefersFrom
