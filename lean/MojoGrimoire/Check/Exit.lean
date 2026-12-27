import MojoGrimoire.Check.Phantom
import MojoGrimoire.Check.Places
import MojoGrimoire.Check.Reach
import MojoGrimoire.Check.Generics

/-!
What the checking of statements and blocks needs where variables end,
where a function returns, where two branches join and after a loop's body
(`MojoGrimoire.Check.Stmt`, `MojoGrimoire.Check.Block`).

Where a variable ends, at the end of its block or when the function
returns, the parts it still holds are destroyed. The compiler destroys a
struct whole, so a variable may not end with a field moved out and not
assigned again while it still holds a part, nor partly built on some path,
with a field never assigned while it holds another (D-0003). A variable that holds nothing may end, unless a field was
moved out of a part held whole (#51). The `self` of `__deinit__`, and a
`deinit` parameter of another method (#842), is the exception: its own
fields may stay moved out, since it is being destroyed field by field. When a function returns, its `mut` parameters and the
`self` of `__init__` must be wholly initialized, since the caller holds
them.

After an `if`, a part of a variable is initialized only when every branch
reaching the join leaves it initialized. A reference is invalidated
when any such branch invalidates it. A loop body
that can reach its end must leave initialized every part that was
initialized before the loop, and may not leave a field moved out that was
initialized before the loop and not moved out, or its next iteration would
use a moved value: like Mojo, the checker reports that as a use of an
uninitialized value. Before the loop means before its condition, which
runs again at the start of each iteration, so a part that the condition
moves out must be assigned again by the body (#272).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the parts `hs` of a value of type `t` hold all of its part
`q`: one of them is at or above `q`, or `q` is a struct and they hold each
of its fields. A part held whole and then given a field again is recorded
as its fields, which hold it all. -/
def holdsAll (prog : Program) (t : Ty) (hs : List Path) (q : Path) : Bool :=
  go (hs.foldl (fun n h => max n h.length) 0) q
where
  /-- `holdsAll` with fuel `n`, at least the depth of the parts in `hs`. -/
  go : Nat → Path → Bool
    | 0, q => hs.any (·.isPrefixOf q)
    | n + 1, q => hs.any (·.isPrefixOf q) ||
      let fs := fieldNames prog (partTy prog t q)
      !fs.isEmpty && fs.all fun f => go n (q ++ [f])

/-- Whether a value of type `t` may be destroyed partly built, given its
uninitialized parts `us`, its parts that may hold a value `hs` and its
pieces `ps`: a part may be uninitialized while another part of it may
hold a value, unless the parts of `hs` below it hold all of it, or a part
may be held whole and another part of it uninitialized, or two disjoint
parts may be one uninitialized and the other held; or a piece may be
uninitialized while a part near it may hold one. A struct is destroyed
whole. The human ruled that a field never assigned counts as one moved
out (R, D-0003). Since `us`, `hs`
and `ps` hold what may be so on some path, a part uninitialized on one
path and held on another counts, as a field moved out on one path does,
unless every path that holds it holds it whole. A part built from its fields is
a piece, and the join of `hs` may fold its fields into it, so the last
condition finds it. The parts from depth `start` down are values of their
own: 1 for the `self` of `__deinit__` or a `deinit` parameter, destroyed
field by field, and 0 for any other value. -/
def partlyBuilt (prog : Program) (t : Ty) (us hs ps : List Path) (start : Nat) : Bool :=
  us.any (fun u => start ≤ u.length && hs.any fun h =>
      let (u', h') := (u.drop start, h.drop start)
      !initialized [u.take start] (h.take start) && u' != h' &&
        !(u'.isPrefixOf h' && holdsAll prog t hs u)) ||
    ps.any fun p => start ≤ p.length && us.any (·.isPrefixOf p) && !initialized hs p

/-- Whether a value of type `t` may not be destroyed, given its uninitialized parts
`us`, its parts moved out `ms`, its parts that may hold a value `hs`, its
touched parts `ts` and its pieces `ps`. It may not when it still holds a
part and a field was moved out of it, or it was moved out whole and then
built from its fields; when a field was moved out of a touched part; or
when it may be partly built. Parts from depth `start` down count, as in
`partlyBuilt`. In a destructor each direct field of `self` is a root. A
field moved whole and rebuilt from its subfields cannot end while any of
its own storage is held. A move of what holds a field cuts off an earlier
touch of it, and what the other roots hold does not count for it. -/
def cannotEnd (prog : Program) (t : Ty) (us ms hs ts ps : List Path) (start : Nat) : Bool :=
  let rebuiltField := start != 0 && ms.any fun q =>
    q.length == start && ps.contains q && !(partsWithin q hs).isEmpty
  let all := ms
  let ms := ms.filter fun m => start == 0 || start < m.length
  let fields := ms.filter (!·.isEmpty)
  let apart (c m : Path) := all.any fun w => c.isPrefixOf w && w.isPrefixOf m && w != m
  let keeps (m : Path) := hs.any fun h => !(start != 0 && all.contains (m.take start) && h.take start != m.take start)
  rebuiltField || fields.any keeps || (ms.contains [] && ps.contains [] && !hs.isEmpty) ||
    ts.any (fun c => fields.any fun m => c.isPrefixOf m && !apart c m) ||
    partlyBuilt prog t us hs ps start

/-- Rejects a variable that cannot end in its present state. Each direct
field of destructor `self` may end independently. A tuple
taken apart ends with the elements left (`movesApart`). -/
def checkEnd (prog : Program) (v : VarState) : CheckM Unit := do
  let start := if v.access == .dying then 1 else 0
  if !movesApart v.name && cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces start then
    flowThrowAt .ends (CheckError.partiallyDestroyed v.name)

/-- Whether a function gives back a result of the type `t` in registers, looking at
most `n` types deep: one used by value (`byValueIn`), a struct that is passed so
(`passedInRegisters`), a view, a `StaticString`, a `DType`, an optional value or a tuple
of such types. -/
def inRegisters (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => byValueIn prog t || t == staticText || t matches .listIter _ (.view _) || match t with
    | .struct "DType" => true
    | .struct s => (findStruct prog s).any fun sd => passedInRegisters sd ||
      (isOptionalTy t || isTupleTy t) && sd.fields.all fun
        | (_, .list u) => if isOptionalTy t then inRegisters prog n u else false
        | (_, u) => inRegisters prog n u
    | _ => false

/-- Rejects the state at a return: every `mut` parameter and the `self` of
`__init__` must be wholly initialized, with no part built from its fields,
and every variable must be allowed to end. A parameter left uninitialized is
reported first: the `mut` parameters in
their order, then the `self` of `__init__` or another `out` parameter. The
caller uses a `mut` parameter whole, so the compiler reports one that is itself
built field by field as a use of it. A result given back in registers
(`inRegisters`) is read at the return, a use of what has no value; one in
memory, as every result of a function that may raise is, is uninitialized at
the return (#1596). In a handler that no error reaches the `read` and `ref`
parameters count too (`keptParams`). -/
def checkExit (prog : Program) : CheckM Unit := flowCheck do
  let s ← get
  let vars := s.vars
  let params := s.keptParams ++ vars.filter (·.access == .constructing)
  let raises := s.raises
  for v in params do
    let read := v.access == .constructing && !raises && inRegisters prog (prog.structs.length + 1) v.ty
    if (read && !v.uninit.isEmpty) || (v.uninit.isEmpty && v.pieces == [[]]) then
      throw (CheckError.uninitializedUse (.var v.name))
    if !v.uninit.isEmpty || !v.pieces.isEmpty then
      throw (CheckError.uninitializedAtExit v.name)
  for v in vars do
    unless v.access matches .readOnly | .refParam do checkEnd prog v

/-- Ends the variables declared since the scope had `n` variables: checks
that each may end, if the end of the scope is reached, and removes them. -/
def endScope (prog : Program) (n : Nat) : CheckM Unit := do
  let s ← get
  let ended := s.vars.take (s.vars.length - n)
  if s.live then
    for v in ended do checkEnd prog v
  set { s with vars := s.vars.drop (s.vars.length - n),
               stale := s.stale.filter fun x => !ended.any (·.name == x) }

/-- The uninitialized parts after two branches: those of either. -/
def joinUninit (a b : List Path) : List Path :=
  b.foldl uninitialize a

/-- A new uninitialized part invalidates that part, its ancestors and its descendants. -/
theorem initialized_uninitialize (parts : List Path) (p q : Path) :
    initialized (uninitialize parts p) q = (initialized parts q && initialized [p] q) := by
  have initialized_iff {paths : List Path} :
      initialized paths q = true ↔ ∀ u ∈ paths, ¬ (u <+: q ∨ q <+: u) := by
    simp [initialized, List.all_eq_true, Bool.eq_false_iff]
  have overlap_of_prefix {a b : Path} (subpath : a <+: b)
      (overlap : b <+: q ∨ q <+: b) : a <+: q ∨ q <+: a := by
    rcases overlap with below | above
    · exact Or.inl (subpath.trans below)
    · exact List.prefix_or_prefix_of_prefix subpath above
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, initialized_iff, List.mem_singleton, forall_eq]
  unfold uninitialize
  split
  · rename_i covered
    obtain ⟨parent, mem, subpath⟩ := List.any_eq_true.mp covered
    have lifts := List.isPrefixOf_iff_prefix.mp subpath
    exact ⟨fun old => ⟨old, fun overlap => old parent mem (overlap_of_prefix lifts overlap)⟩, And.left⟩
  · constructor
    · intro after
      refine ⟨?_, after p (List.mem_cons_self ..)⟩
      intro u mem overlap
      by_cases subpath : p <+: u
      · exact after p (List.mem_cons_self ..) (overlap_of_prefix subpath overlap)
      · have far : p.isPrefixOf u = false :=
          Bool.eq_false_iff.mpr (fun related => subpath (List.isPrefixOf_iff_prefix.mp related))
        exact after u (.tail _ (List.mem_filter.mpr ⟨mem, by simp [far]⟩)) overlap
    · intro both u member
      rcases List.mem_cons.mp member with rfl | mem
      · exact both.2
      · exact both.1 u (List.mem_filter.mp mem).1

/-- Definite initialization at a branch join requires the queried part to be
initialized on both paths. This applies at every depth in a struct. -/
theorem initialized_join (left right : List Path) (q : Path) :
    initialized (joinUninit left right) q = (initialized left q && initialized right q) := by
  induction right generalizing left with
  | nil => simp [joinUninit, initialized]
  | cons p rest ih =>
    change initialized (joinUninit (uninitialize left p) rest) q = _
    rw [ih, initialized_uninitialize, Bool.and_assoc]
    simp [initialized]

/-- The variable `v` with the parts moved out, the parts that may hold a
value, the touched parts and the pieces of `w` added: what either of two
paths may leave. -/
def joinMay (v w : VarState) : VarState :=
  { v with moved := union v.moved w.moved, held := joinUninit v.held w.held,
           touched := union v.touched w.touched, pieces := union v.pieces w.pieces }

/-- The state after two branches that started from the same state: a part
is uninitialized, a field moved out, or a reference invalidated, when either
branch leaves it so. A branch that cannot reach its end does not count, nor does
a handler that no error reaches (`State.phantom`). In such a handler nothing has a
value where two ways meet, even if one of them does not come so far. -/
def joinStates (a b : State) : State :=
  if a.phantom && b.phantom then { phantomOf a with live := a.live || b.live }
  else if !a.live || a.phantom && b.live then b
  else if !b.live || b.phantom && a.live then a
  else { a with
         vars := List.zipWith (fun v w =>
             { joinMay v w with uninit := joinUninit v.uninit w.uninit })
           a.vars b.vars,
         stale := union a.stale b.stale }

/-- Rejects a loop that, from the state `before` its condition, ends its
body in the state `after` with a part uninitialized that was initialized
before, or with a part moved out that was initialized and not moved out
before: the next iteration would use it uninitialized. A part uninitialized before the loop
may be assigned and moved out in each iteration. -/
def checkLoop (before after : State) : CheckM Unit := flowCheck do
  if after.live && !after.phantom then
    for (v, w) in List.zip before.vars after.vars do
      let fresh := w.uninit.filter (fun u => !v.uninit.any (·.isPrefixOf u)) ++
        w.moved.filter fun m => !v.moved.contains m && !v.uninit.any (·.isPrefixOf m)
      if let some u := fresh.head? then throw (CheckError.uninitializedUse (partPlace v.name u))

/-- What two `break` or two `continue` statements of one loop leave for
the point they go to, joined as two branches are (`joinStates`). -/
def joinEdge : Option LoopEdge → LoopEdge → LoopEdge
  | none, e => e
  | some (vs, st), (ws, st') =>
    (List.zipWith (fun v w => { joinMay v w with uninit := joinUninit v.uninit w.uninit }) vs ws,
      union st st')

/-- The state `s` at a point that the `break` or `continue` statements
that left `e` also reach. -/
def joinWithEdge (s : State) : Option LoopEdge → State
  | none => s
  | some (vs, st) => joinStates s { s with vars := vs, stale := st, live := true }

/-- Checks the jump `k`, a `break` or a `continue` for the most part. Inside a loop, the
variables of the scopes it leaves end there, and what it leaves joins what
the loop's other statements of its kind leave: a `break` for the loop's
exit, a `continue` for its next test. The point after it cannot be
reached. Outside any loop it changes nothing: the point after it can
still be reached, and the function's body reports it (`exitOutside`). The
failure of a case leaves it for the cases after it in the same way. In a handler
that no error reaches, only a `break` makes the point after its loop one that can
be reached, where nothing has a value (`joinStates`). -/
def checkLoopExit (prog : Program) (k : LoopExit) : CheckM Unit := do
  let s ← get
  if !s.live then return
  if s.phantom then return ← set { s with
    live := false
    breaks := match k, s.loop with
      | .breakLoop, some n => some (joinEdge s.breaks (s.vars.drop (s.vars.length - n), s.stale))
      | _, _ => s.breaks }
  match if k == .nextCase then s.next else s.loop with
  | none => pure ()
  | some n =>
    let ended := s.vars.take (s.vars.length - n)
    for v in ended do checkEnd prog v
    let s ← get
    let kept (x : Name) := !ended.any (·.name == x)
    let edge : LoopEdge := (s.vars.drop (s.vars.length - n), s.stale.filter kept)
    match k with
    | .breakLoop => set { s with breaks := some (joinEdge s.breaks edge), live := false }
    | .continueLoop => set { s with continues := some (joinEdge s.continues edge), live := false }
    | .nextCase => set { s with failures := some (joinEdge s.failures edge), live := false }

mutual
/-- Whether the statement `s` holds a `break` or a `continue` of the loop
around it: not one of a loop nested in it. -/
def Stmt.ownExits : Stmt → Bool
  | .loopExit _ => true
  | .ifElse _ yes no => blockOwnExits yes || blockOwnExits no
  | _ => false

/-- Whether the block `b` holds a `break` or a `continue` of the loop
around it. -/
def blockOwnExits : List Stmt → Bool
  | [] => false
  | s :: rest => Stmt.ownExits s || blockOwnExits rest
end

mutual
/-- Whether the statement `s` holds a `break` or a `continue`, of any loop. -/
def Stmt.anyExit : Stmt → Bool
  | .loopExit _ => true
  | .ifElse _ yes no => blockAnyExit yes || blockAnyExit no
  | .whileLoop _ body => blockAnyExit body
  | _ => false

/-- Whether the block `b` holds a `break` or a `continue`, of any loop. -/
def blockAnyExit : List Stmt → Bool
  | [] => false
  | s :: rest => Stmt.anyExit s || blockAnyExit rest
end

mutual
/-- A statement without a `break` or a `continue` holds none of its own. -/
theorem Stmt.ownExits_of_anyExit : (s : Stmt) → Stmt.anyExit s = false → Stmt.ownExits s = false
  | .ifElse _ yes no, h => by
    simp only [Stmt.anyExit, Bool.or_eq_false_iff] at h
    simp [Stmt.ownExits, blockOwnExits_of_anyExit yes h.1, blockOwnExits_of_anyExit no h.2]
  | .loopExit _, h => by simp [Stmt.anyExit] at h
  | .pass, _ | .expr _, _ | .ret _, _ | .decl .., _ | .assign .., _ | .print _, _
  | .whileLoop .., _ | .refDecl .., _ | .discard _, _ | .drop _, _ | .dropIfPresent _, _ => rfl

/-- A block without a `break` or a `continue` holds none of its own. -/
theorem blockOwnExits_of_anyExit : (b : List Stmt) → blockAnyExit b = false → blockOwnExits b = false
  | [], _ => rfl
  | s :: rest, h => by
    simp only [blockAnyExit, Bool.or_eq_false_iff] at h
    simp [blockOwnExits, Stmt.ownExits_of_anyExit s h.1, blockOwnExits_of_anyExit rest h.2]
end

mutual
/-- The first reachable exit outside a loop and, if there is none,
whether the statement always leaves the block. The failure of a case goes on
with the cases after it, so only the end of one of them can reach the
statement after a `match`. Inside a loop only a reachable break can leave
the loop. A continue ends its path just as a return does. -/
def stmtExitFrom (s : Stmt) (inside : Bool) : Option LoopExit × Bool :=
  match s with
  | .loopExit .nextCase => (none, true)
  | .loopExit k => if inside && k == .continueLoop then (none, true) else (some k, false)
  | .ret _ => (none, true)
  | .ifElse c yes no =>
    match (if canTake c true then blockExitFrom yes inside else (none, true)) with
    | (some k, _) => (some k, false)
    | (none, endsYes) =>
      match (if canTake c false then blockExitFrom no inside else (none, true)) with
      | (some k, _) => (some k, false)
      | (none, endsNo) => (none, endsYes && endsNo)
  | .whileLoop c body => (none, !canTake c false && (blockExitFrom body true).1.isNone)
  | _ => (none, false)

/-- The first reachable exit of the block. Inside a loop this finds
a break targeting this loop, skipping breaks of nested loops. -/
def blockExitFrom (b : List Stmt) (inside : Bool) : Option LoopExit × Bool :=
  match b with
  | [] => (none, false)
  | s :: rest =>
    match stmtExitFrom s inside with
    | (some k, _) => (some k, false)
    | (none, true) => (none, true)
    | (none, false) => blockExitFrom rest inside
end

/-- A statement outside any loop starts with no break target. -/
def stmtExitOutside (s : Stmt) : Option LoopExit × Bool := stmtExitFrom s false

/-- A block outside any loop starts with no break target. -/
def blockExitOutside (b : List Stmt) : Option LoopExit × Bool := blockExitFrom b false

theorem blockExitOutside_cons (s : Stmt) (rest : List Stmt) :
    blockExitOutside (s :: rest) =
      match stmtExitOutside s with
      | (some k, _) => (some k, false)
      | (none, true) => (none, true)
      | (none, false) => blockExitOutside rest := by
  rw [blockExitOutside, blockExitFrom]
  rfl

/-- The first `break` or `continue` outside any loop that can be reached
in the body `b`, which the body reports as `notInLoop`. -/
def exitOutside (b : List Stmt) : Option LoopExit := (blockExitOutside b).1

/-- An empty body holds no `break` or `continue`. -/
theorem exitOutside_nil : exitOutside [] = none := rfl

/-- A block of statements none of which is a `break`, a `continue`, a
`return` or an `if` that holds one reaches its end, with no `break` or
`continue` outside a loop. -/
theorem blockExitOutside_quiet (b : List Stmt) (h : ∀ s ∈ b, stmtExitOutside s = (none, false)) :
    blockExitOutside b = (none, false) := by
  induction b with
  | nil => rfl
  | cons s rest ih =>
    rw [blockExitOutside_cons, h s List.mem_cons_self]
    exact ih fun t mem => h t (List.mem_cons_of_mem _ mem)

end MojoGrimoire.Check
