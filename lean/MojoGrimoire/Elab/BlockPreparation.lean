import MojoGrimoire.Elab.Mark
import MojoGrimoire.Elab.KeepTemps

/-!
The block walks before destruction keep only the ordered types. A new
statement starts with empty aliases, targets and origins, so only the
table of types travels to the next statement. Sibling blocks inherit
the same scope even when numbering passes from one to the other.
-/

namespace MojoGrimoire.Elab.BlockPreparation

open MojoGrimoire.Core

structure Types where
  env : TyEnv
  cache : BlockTable.Cache Ty

def start (env : TyEnv) : Types := ⟨env, BlockTable.seed env⟩

def blank : Slots := {fieldwise := [], parts := [], aliases := [], binds := [], targets := [], kept := []}

def advance (prog : Program) (t : Types) (s : Stmt) : Types :=
  let step := indexedAfter prog {blank with scope.types := t.cache} t.env s
  ⟨step.2, step.1.scope.types⟩

theorem advance_eq (prog : Program) (t : Types) (s : Stmt) :
    (advance prog t s).env = (scopeAfter prog blank t.env s).2 := by
  have empty : ({blank with scope.types := t.cache} : Slots) = blank :=
    congrArg (fun c => {blank with scope := c}) (Subsingleton.elim _ blank.scope)
  simp only [advance, indexedAfter, refreshed_eq, empty]

mutual
def mark (prog : Program) (t : Types) : Stmt → Stmt
  | .ifElse c a b =>
    .ifElse (markExpr prog t.env false false c) (marks prog t a) (marks prog t b)
  | .whileLoop c body => .whileLoop (markExpr prog t.env false false c) (marks prog t body)
  | s => markStmt prog t.env s

def marks (prog : Program) (t : Types) : List Stmt → List Stmt
  | [] => []
  | s :: rest => mark prog t s :: marks prog (advance prog t s) rest
end

mutual
theorem mark_eq (prog : Program) (t : Types) (s : Stmt) :
    mark prog t s = markStmt prog t.env s := by
  cases s with
  | ifElse | whileLoop => simp only [mark, markStmt, marks_eq]
  | _ => rfl

theorem marks_eq (prog : Program) (t : Types) (b : List Stmt) :
    marks prog t b = markBlock prog t.env b := by
  cases b with
  | nil => rfl
  | cons s rest =>
    simp only [marks, mark_eq, marks_eq prog (advance prog t s) rest, advance_eq, markBlock, blank]
end

def marked (prog : Program) (env : TyEnv) := marks prog (start env)

@[csimp] theorem markBlock_eq_marked : markBlock = marked := by
  funext prog env b
  exact (marks_eq prog (start env) b).symm

mutual
def number (prog : Program) (t : Types) (k : Nat) (keep : Bool) : Stmt → List Stmt × Nat
  | .ifElse c a b =>
    let r := tempExpr prog t.env (k, []) c keep
    let ra := numbers prog t r.2.1 keep a
    let rb := numbers prog t ra.2 keep b
    (tempDecls r.2.2 ++ [.ifElse r.1 ra.1 rb.1], rb.2)
  | .whileLoop c body =>
    let r := tempExpr prog t.env (k, []) c keep
    let rb := numbers prog t r.2.1 keep body
    (tempDecls r.2.2 ++ [.whileLoop r.1 rb.1], rb.2)
  | s => tempStmt prog t.env k s keep

def numbers (prog : Program) (t : Types) (k : Nat) (keep : Bool) : List Stmt → List Stmt × Nat
  | [] => ([], k)
  | s :: rest =>
    let r := number prog t k (keep && keepsBlock (s :: rest)) s
    let q := numbers prog (advance prog t s) r.2 keep rest
    (r.1 ++ q.1, q.2)
end

mutual
theorem number_eq (prog : Program) (t : Types) (k : Nat) (keep : Bool) (s : Stmt) :
    number prog t k keep s = tempStmt prog t.env k s keep := by
  cases s with
  | ifElse | whileLoop => simp only [number, tempStmt, numbers_eq]
  | _ => rfl
termination_by structural s

theorem numbers_eq (prog : Program) (t : Types) (k : Nat) (keep : Bool) (b : List Stmt) :
    numbers prog t k keep b = tempBlock prog t.env k b keep := by
  cases b with
  | nil => rfl
  | cons s rest =>
    simp only [numbers, number_eq, numbers_eq, advance_eq, tempBlock, blank]
termination_by structural b
end

def named (prog : Program) (env : TyEnv) (b : List Stmt) : List Stmt :=
  match keepsBlock b with
  | true => keepBlock false [] (numbers prog (start env) 0 true b).1
  | false => (numbers prog (start env) 0 false b).1

@[csimp] theorem namedTemps_eq_named : namedTemps = named := by
  funext prog env b
  unfold namedTemps named
  cases keepsBlock b <;> simp only [numbers_eq, start]

end MojoGrimoire.Elab.BlockPreparation
