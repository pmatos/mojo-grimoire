import Lean.Compiler.IR.EmitUtil
import MojoGrimoire.Elab.Program
import MojoGrimoire.Parse.Lexer

/-!
The cost of finding what a `ref` variable may refer into (#971), in a scope
with many variables and `ref` variables. `scanned` counts the search as it
is defined, which reads the whole scope again for each variable of it. The
search that `bindsRef` uses (`refersFromCounted`) reads the scope twice, and at each
variable the entries for the references that the bound expression names.
The last tests count index visits, origin searches and scope extensions
across the move pass. Ordinary type resolution and the move rules
themselves are outside this count.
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

/-- The additions to the scope, before the move rules use them. -/
private def added (scope : TyEnv) (e : Expr) : TyEnv :=
  let index := MoveIndex.Index.extend (.node {} []) scope
  (MoveIndex.refEntries { structs := [holder], funs := [] } scope index.value "z" e).value

-- Type lookup sees the first occurrence. Origins see both, even across a shadow.
#guard added [("x", .int), ("y", .int), ("x", .bool)] (.place (.var "x")) ==
  [("z", .int), ("&z", .noneType), ("&&x", .struct "z"), ("&&x", .struct "z")]
#guard added [("&x", .int)] (.place (.var "&x")) == [("z", .int), ("&z", .noneType)]
#guard added [] (.place (.var "missing")) == [("&z", .noneType)]
#guard added [("`一`", .int), ("`丁`", .bool)] (.place (.var "`丁`")) ==
  [("z", .bool), ("&z", .noneType), ("&&`丁`", .struct "z")]
-- A shadowed origin still contributes, in the order of the variables it relates.
#guard (added [("x", .int), ("&&h.t", .int), ("h", .int), ("&&h.t", .struct "x"), ("x", .bool)]
  (.place (.var "x"))).map (·.1) == ["z", "&z", "&&x", "&&h", "&&x"]
#guard (added env (.place (.var "q"))).map (·.1) == ["z", "&z", "&&q", "&&r", "&&h"]
#guard (added env (.place (.field h "t"))).map (·.1) == ["z", "&z", "&&h.t"]
#guard (added env (.place (.field (.var "r") "t"))).map (·.1) == ["z", "&z", "&&r", "&&h"]

-- Neither expression mentions a name in scope. Type resolution searches
-- the scope zero times for the function and three times for the nested
-- receiver. Both cost just the two origin passes and the reference mark.
private def fallback (e : Expr) : Nat :=
  let index := MoveIndex.Index.extend (.node {} []) env
  (MoveIndex.refEntries prog env index.value "z" e).work

#guard fallback (.call "f" []) == 2 * env.length + 1
#guard
  let inner := Place.deref "a" (.temp "missing1" (.method (.var "missing2") "f" []))
  fallback (.place (.deref "b" (.temp "missing3" (.method inner "g" [])))) == 2 * env.length + 1

-- Equal results cannot distinguish the two implementations. Check the
-- compiled caller, as in LongLoops, and follow it to the counted pass.
open Lean IR in
run_meta do
  let env ← getEnv
  for (caller, callee) in [(``elabMoved, ``MoveIndex.moved), (``MoveIndex.moved, ``MoveIndex.run)] do
    let some decl := findEnvDecl env caller | throwError "{caller} is not compiled"
    let used := collectUsedDecls env [decl]
    unless used.contains callee && !used.contains ``moveBlock do
      throwError "expected {caller} to call {callee} for moves at last use"

/-- Separate all declarations from all stores, also in a child scope.
The last copy of the incoming list must turn into a move. -/
private def stores (n : Nat) (branch moved : Bool) : List Stmt :=
  let writes := (List.range n).map fun i =>
    let p := Place.var s!"r{i}"
    Stmt.assign p (.binary .add (.place p) (.int 1))
  let source := Place.var "source"
  let copy := Stmt.decl "target" (.list .int) (some (if moved then movedOf source else .place source))
  let body := bindings n ++ writes ++ [copy] ++ (if moved then [] else [.drop source]) ++
    [.print [.place (.var "target")]]
  if branch then [.ifElse (.bool true) body []] else body

private def measured (n : Nat) (branch : Bool) : IO Nat := do
  let initial : TyEnv := [("source", .list .int)]
  let body := stores n branch false
  let actual := moveBlock prog initial body
  let result := MoveIndex.run prog initial body
  unless actual == stores n branch true && result.value == actual do
    throw (IO.userError s!"unexpected moveBlock result at {n}, branch {branch}")
  return result.work

-- The old scope searches alone are a lower bound on the old whole pass,
-- also inside the branch. Count the new pass from the incoming scope.
#eval do
  let n := 100
  let (a, b) := (whole refersFromCounted n, whole refersFromCounted (2 * n))
  for branch in [false, true] do
    let c ← measured n branch
    let d ← measured (2 * n) branch
    unless a * 3 ≤ b && 3 * n < c && d < c * 3 && d < b do
      throw (IO.userError s!"moveBlock branch {branch}: old {a} → {b}, new {c} → {d}")

-- A distinct character between backticks in every declaration. Searching
-- one list of sibling characters twice per insertion used quadratic work
-- even in the absence of a single reference.
private def quoted (n : Nat) : Nat :=
  let body := (List.range n).map fun i =>
    let name := MojoGrimoire.Parse.quotedName (String.singleton (Char.ofNat (0x4E00 + i)))
    Stmt.decl name .int (some (.int i))
  (MoveIndex.run prog [] body).work

#eval do
  let (a, b) := (quoted 128, quoted 256)
  unless 128 < a && b < 3 * a do
    throw (IO.userError s!"quoted declarations: {a} → {b}")

end MojoGrimoireTest.Elab.RefersFrom
