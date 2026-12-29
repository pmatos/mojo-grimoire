import MojoGrimoire.Elab.LastMoves

/-!
The environment of the last-use pass (#971). Keep the list for the
ordinary move rules. Index it persistently so that a binding to a variable
can usually find its type and all its origins without searching the list.
The two arms of a branch start from the same index.

A type named `struct x` anywhere in the list can encode an origin of
`x`, even when a nearer declaration hides it. In that case use the full
ordered search, as for fields and calls. In its absence the only possible
origin is `x` itself, once per occurrence. The type still comes from the
first occurrence alone.
-/

namespace MojoGrimoire.Elab.MoveIndex

open MojoGrimoire.Core MojoGrimoire.Check

structure Entry where
  first : Option Ty := none
  copies : Nat := 0
  indirect : Bool := false

/-- One edge per hexadecimal digit of the UTF-8 bytes. Even when every
quoted name starts with a different character, there are at most sixteen
siblings to search or copy at any level. -/
inductive Index where
  | node (entry : Entry) (edges : List (Nat × Index))

namespace Index

def child (c : Nat) : List (Nat × Index) → Counted Index
  | [] => ⟨.node {} [], 0⟩
  | (d, t) :: more =>
    if c = d then ⟨t, 1⟩ else
      let tail := child c more
      ⟨tail.value, tail.work + 1⟩

def replace (c : Nat) (t : Index) : List (Nat × Index) → Counted (List (Nat × Index))
  | [] => ⟨[(c, t)], 1⟩
  | (d, u) :: more =>
    if c = d then ⟨(c, t) :: more, 1⟩ else
      let tail := replace c t more
      ⟨(d, u) :: tail.value, tail.work + 1⟩

theorem child_replace (c d : Nat) (t : Index) (edges : List (Nat × Index)) :
    (child d (replace c t edges).value).value = if d = c then t else (child d edges).value := by
  induction edges with
  | nil => simp only [replace, child]; grind
  | cons pair more ih =>
    obtain ⟨k, u⟩ := pair
    simp only [replace]
    split <;> simp only [child] <;> grind

def get (t : Index) : List Nat → Counted Entry
  | [] => match t with | .node e _ => ⟨e, 1⟩
  | c :: cs =>
    let .node _ edges := t
    let next := child c edges
    let hit := next.value.get cs
    ⟨hit.value, next.work + hit.work + 1⟩

def change (t : Index) (f : Entry → Entry) : List Nat → Counted Index
  | [] => match t with | .node e edges => ⟨.node (f e) edges, 1⟩
  | c :: cs =>
    let .node e edges := t
    let next := child c edges
    let branch := next.value.change f cs
    let updated := replace c branch.value edges
    ⟨.node e updated.value, next.work + branch.work + updated.work + 1⟩

theorem get_change (t : Index) (f : Entry → Entry) (key query : List Nat) :
    ((t.change f key).value.get query).value =
      if query = key then f (t.get query).value else (t.get query).value := by
  induction key generalizing t query with
  | nil => cases t <;> cases query <;> simp [change, get]
  | cons c cs ih =>
    cases t with
    | node e edges =>
      cases query with
      | nil => rfl
      | cons d ds =>
        simp only [change, get, child_replace, List.cons.injEq]
        by_cases h : d = c
        · subst d; simp [ih]
        · simp [h]

/-- Split each byte into two digits, retaining leading zeros. -/
def digits : List UInt8 → List Nat
  | [] => []
  | b :: bs => b.toNat / 16 :: b.toNat % 16 :: digits bs

def key (x : Name) : List Nat := digits x.toByteArray.data.toList

theorem key_inj {x y : Name} : key x = key y ↔ x = y := by
  have recover (bs cs : List UInt8) (eq : digits bs = digits cs) : bs = cs := by
    induction bs generalizing cs with
    | nil => cases cs <;> simp_all [digits]
    | cons b bs ih =>
      cases cs with
      | nil => simp [digits] at eq
      | cons c cs =>
        simp only [digits, List.cons.injEq] at eq
        obtain ⟨high, low, rest⟩ := eq
        have same : b = c := UInt8.toNat_inj.mp (by omega)
        rw [same, ih cs rest]
  exact ⟨fun h => String.toByteArray_inj.mp (ByteArray.ext
    (Array.toList_inj.mp (recover _ _ h))), fun h => congrArg key h⟩

def record (t : Index) : Ty → Counted Index
  | .struct x => t.change (fun e => { e with indirect := true }) (key x)
  | _ => ⟨t, 0⟩

def push (t : Index) (y : Name) (ty : Ty) : Counted Index :=
  let marked := t.record ty
  let added := marked.value.change (fun e => { e with first := some ty, copies := e.copies + 1 }) (key y)
  ⟨added.value, marked.work + added.work + 1⟩

/-- Index the new entries from right to left. -/
def extend (t : Index) : TyEnv → Counted Index
  | [] => ⟨t, 0⟩
  | (y, ty) :: more =>
    let tail := t.extend more
    let added := tail.value.push y ty
    ⟨added.value, tail.work + added.work⟩

def Correct (t : Index) (env : TyEnv) : Prop :=
  ∀ x : Name, (t.get (key x)).value =
    ⟨env.lookup x, env.countP (·.1 == x), !(namedRefs env (.place (.var x))).value.isEmpty⟩

theorem empty_correct : Correct (.node {} []) [] := by
  intro x
  have empty (cs : List Nat) : (get (.node {} []) cs).value = {} := by
    induction cs <;> simp_all [get, child]
  rw [empty]
  rfl

theorem get_record (t : Index) (ty : Ty) (x : Name) :
    ((t.record ty).value.get (key x)).value =
      let old := (t.get (key x)).value
      { old with indirect := (match ty with
          | .struct q => exprMentions q (.place (.var x)) != 0
          | _ => false) || old.indirect } := by
  cases ty with
  | struct q =>
    by_cases h : x = q
    · subst q; simp [record, get_change, exprMentions, placeMentions]
    · simp [record, get_change, key_inj, h, Ne.symm h, exprMentions, placeMentions]
  | _ => rfl

theorem Correct.push {t : Index} {env : TyEnv} (h : t.Correct env) (y : Name) (ty : Ty) :
    (t.push y ty).value.Correct ((y, ty) :: env) := by
  intro x
  have present (b : Bool) (a : Name × Ty) (l : TyEnv) :
      (!(if b then a :: l else l).isEmpty) = (b || !l.isEmpty) := by cases b <;> rfl
  simp only [Index.push, get_change, key_inj, get_record, h x, List.lookup_cons,
    List.countP_cons, namedRefs, Counted.filter_value, List.filter_cons, present]
  by_cases same : x = y
  · subst y; simp; cases ty <;> rfl
  · simp [same, Ne.symm same, beq_eq_false_iff_ne.mpr same]
    cases ty <;> rfl

theorem Correct.extend {t : Index} {env : TyEnv} (h : t.Correct env) (more : TyEnv) :
    (t.extend more).value.Correct (more ++ env) := by
  induction more with
  | nil => exact h
  | cons b more ih =>
    obtain ⟨y, ty⟩ := b
    simp only [Index.extend, List.cons_append]
    exact ih.push y ty

end Index

/-- The order of the environment matters even when every hit names the
same variable. Each such hit contributes exactly one identical origin. -/
def direct (n : Nat) (r x : Name) : TyEnv :=
  if x.startsWith "&" then [] else List.replicate n ("&&" ++ x, .struct r)

theorem direct_eq (env : TyEnv) (r x : Name)
    (clear : (namedRefs env (.place (.var x))).value = []) :
    direct (env.countP (·.1 == x)) r x = (refersFromCounted env r (.place (.var x))).value := by
  rw [refersFromCounted_value]
  simp only [refersFrom, List.any_cons, refsInto_any, clear, List.any_nil, Bool.or_false]
  clear clear
  simp only [exprMentions, placeMentions]
  induction env with
  | nil => simp [direct]
  | cons b env ih =>
    obtain ⟨y, ty⟩ := b
    by_cases same : y = x
    · subst y
      simp only [List.countP_cons, List.filterMap_cons, beq_self_eq_true, ↓reduceIte]
      cases hidden : x.startsWith "&" <;>
        simp only [direct, hidden, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      · rw [List.replicate_succ]
        exact congrArg (List.cons ("&&" ++ x, Ty.struct r)) ih
      · exact ih
    · simp [same, ih]

/-- Charge construction of the new entries separately from copying them
onto the scope and indexing them. -/
def bindings (r : Name) (ty : Option Ty) (origins : Counted TyEnv) : Counted TyEnv :=
  let added := (ty.map (r, ·)).toList ++ (refMark r, .noneType) :: origins.value
  ⟨added, origins.work + added.length⟩

/-- Only the origins need the full search when a variable may itself
be a reference. For other expressions count the origin search and
entries added. Ordinary type resolution (`placeTyOf` or `refCallee`)
can perform zero or many lookups and is outside this count. -/
def refEntries (prog : Program) (env : TyEnv) (t : Index) (r : Name) : Expr → Counted TyEnv
  | .place (.var x) =>
    let hit := t.get (Index.key x)
    let origins := if hit.value.indirect then refersFromCounted env r (.place (.var x))
      else ⟨direct hit.value.copies r x, 0⟩
    let added := bindings r hit.value.first origins
    ⟨added.value, hit.work + added.work⟩
  | e =>
    let ty := match e with
      | .place p => placeTyOf prog env p
      | _ => (refCallee prog env e).map (·.1.result)
    bindings r ty (refersFromCounted env r e)

theorem refEntries_value (prog : Program) {env : TyEnv} {t : Index} (h : t.Correct env)
    (r : Name) (e : Expr) : (refEntries prog env t r e).value ++ env = bindsRef prog env r e := by
  unfold refEntries
  split
  · next x =>
    simp only [bindings, h x, bindsRef, placeTyOf, List.append_assoc, List.cons_append]
    cases clear : (namedRefs env (.place (.var x))).value with
    | nil => simp [direct_eq env r x clear]
    | cons => rfl
  · simp only [bindings, bindsRef, List.append_assoc, List.cons_append]
    cases e <;> rfl

def entries (prog : Program) (env : TyEnv) (t : Index) : Stmt → Counted TyEnv
  | .decl x ty _ => ⟨[(x, ty)], 1⟩
  | .refDecl r e => refEntries prog env t r e
  | _ => ⟨[], 0⟩

theorem entries_value (prog : Program) {env : TyEnv} {t : Index} (h : t.Correct env) (s : Stmt) :
    (entries prog env t s).value ++ env = bindsAfter prog env s := by
  cases s with
  | refDecl r e => exact refEntries_value prog h r e
  | _ => rfl

mutual
/-- Count statement cells, new scope entries, index digits and sibling
visits, and the searches in `refersFromCounted`. The unchanged expression
and drop rules, including their type lookups, contribute no work here. -/
def stmt (prog : Program) (env : TyEnv) (t : Index) : Stmt → Counted Stmt
  | .ifElse c a b =>
    let yes := block prog env t a
    let no := block prog env t b
    ⟨.ifElse (moveCond prog env c) yes.value no.value, yes.work + no.work⟩
  | .whileLoop c body =>
    let inner := block prog env t body
    ⟨.whileLoop (moveExpr prog env c) inner.value, inner.work⟩
  | s => ⟨moveStmt prog env s, 0⟩

def block (prog : Program) (env : TyEnv) (t : Index) : List Stmt → Counted (List Stmt)
  | [] => ⟨[], 0⟩
  | s :: rest =>
    let here := stmt prog env t s
    let fresh := entries prog env t s
    let next := t.extend fresh.value
    let scope := Counted.prepend env fresh.value
    let tail := block prog scope.value next.value rest
    ⟨(unmadeCopy prog env here.value tail.value).getD (fuseMove prog env here.value tail.value),
      1 + here.work + fresh.work + next.work + scope.work + tail.work⟩
end

mutual
theorem stmt_value (prog : Program) (env : TyEnv) (t : Index) (h : t.Correct env) (s : Stmt) :
    (stmt prog env t s).value = moveStmt prog env s := by
  match s with
  | .ifElse c a b => simp only [stmt, moveStmt, block_value prog env t h a, block_value prog env t h b]
  | .whileLoop c body => simp only [stmt, moveStmt, block_value prog env t h body]
  | .decl .. | .refDecl .. | .assign .. | .expr .. | .discard .. | .print .. | .ret ..
  | .pass | .loopExit .. | .drop .. | .dropIfPresent .. => rfl

theorem block_value (prog : Program) (env : TyEnv) (t : Index) (h : t.Correct env) (b : List Stmt) :
    (block prog env t b).value = moveBlock prog env b := by
  match b with
  | [] => rfl
  | s :: rest =>
    simp only [block, moveBlock, stmt_value prog env t h s, Counted.prepend_value]
    rw [block_value prog _ _ (h.extend (entries prog env t s).value) rest, entries_value prog h s]
end

/-- Include building the index of the incoming scope in the count. -/
def run (prog : Program) (env : TyEnv) (b : List Stmt) : Counted (List Stmt) :=
  let initial := Index.extend (.node {} []) env
  let result := block prog env initial.value b
  ⟨result.value, initial.work + result.work⟩

def moved (prog : Program) (env : TyEnv) (b : List Stmt) := (run prog env b).value

@[csimp] theorem moveBlock_eq_moved : moveBlock = moved := by
  funext prog env b
  have h := Index.empty_correct.extend env
  rw [List.append_nil] at h
  exact (block_value prog env _ h b).symm

end MojoGrimoire.Elab.MoveIndex
