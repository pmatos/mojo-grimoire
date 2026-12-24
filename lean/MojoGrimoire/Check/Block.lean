import MojoGrimoire.Check.Cleanup
import MojoGrimoire.Check.Params
import MojoGrimoire.Check.StmtEquations

/-!
The checking of blocks: the statements of a block in order, the conditions
of `if` and loops, and the joins of their branches and iterations. A body
starts from the states its parameters enter in (`paramState`,
`bodyStates`), including the `None`-typed receiver that the compiler gives a
method that declares its `self` `out` outside `__init__`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How a method that is not `__init__` and declares its `self` `out` holds
it: the compiler gives that `self` the type `None`, so it has no field, no
initializer and is never built, and reading it is a use of an uninitialized
value. -/
def outSelfState (prm : Param) : VarState :=
  ⟨prm.name, .noneType, .constructing, [], [], [], [], [[]]⟩

/-- Only a declared struct without fields starts an explicit initializer
with a complete receiver (#161). -/
def fieldless (prog : Program) : Ty → Bool
  | .struct s => (findStruct prog s).any (·.fields.isEmpty)
  | _ => false

/-- An initializer's receiver remains an output even when it already holds
a complete value. Moving it out then requires a replacement before exit. -/
def initSelfState (prm : Param) (whole : Bool) : VarState :=
  ⟨prm.name, prm.ty, .constructing, if whole then [] else [[]], [], if whole then [[]] else [], [], []⟩

/-- The parameter records at body entry. Only `out self` needs the
declaration context: in an initializer (`initName`) a fieldless receiver is already whole,
in another method the receiver has type `None`. Other `out` parameters
are ordinary results, including those whose type has no fields. -/
def bodyStates (prog : Program) (fd : FunDecl) : List VarState :=
  fd.params.reverse.map fun prm =>
    if prm.conv == .out && prm.name == "self" then
      if initName fd.name then initSelfState prm (fieldless prog prm.ty)
      else outSelfState prm
    else paramState prm

/-- The state of each parameter has the parameter's name. -/
theorem bodyStates_names (prog : Program) (fd : FunDecl) :
    (bodyStates prog fd).map VarState.name = (fd.params.map Param.name).reverse := by
  simp only [bodyStates, List.map_map, List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro prm _
  simp only [Function.comp_apply]
  split
  · split <;> rfl
  · cases c : prm.conv <;> simp [paramState, c]

/-- Entry depends only on the name, parameters and which types are fieldless. -/
theorem bodyStates_congr {prog prog' : Program} {fd fd' : FunDecl}
    (fields : fieldless prog' = fieldless prog) (params : fd'.params = fd.params) (names : fd'.name = fd.name) :
    bodyStates prog' fd' = bodyStates prog fd := by
  simp only [bodyStates, fields, params, names]

/-- A declaration whose parameters are not `out` starts its body from the
states that `paramState` gives. -/
theorem bodyStates_of_no_out (prog : Program) (fd : FunDecl) (ordinary : ∀ prm ∈ fd.params, prm.conv ≠ .out) :
    bodyStates prog fd = fd.params.reverse.map paramState := by
  simp only [bodyStates]
  apply List.map_congr_left
  intro prm mem
  have hb : (prm.conv == .out) = false :=
    beq_eq_false_iff_ne.mpr (ordinary prm (List.mem_reverse.mp mem))
  simp [hb]

/-- Checks the condition `c` of an `if` or a loop: it must be a `Bool`. -/
def checkCond (prog : Program) (c : Expr) : CheckM Unit := do
  let t ← checkExpr prog c
  -- What a method answers to the test is no test itself (#2047).
  if let .call f _ := c then
    if t != .bool && (calleeMethod f).any (·.2.1 == "__bool__") then throw (.missingMethod t "__bool__")
  expect .bool t

/-- The private heads for protected code, normal completion, cleanup, cleanup
but after an error, and the copies of a cleanup for the ways out (`wayOf`).
The head of a case of a `match` is not one: nothing in a case is protected. -/
def guardedHead : Expr → Bool
  | .call "$try" [] | .call "$success" [] | .call "$finally" [] | .call "$leaving" [] => true
  | c => (wayOf c).isSome

/-- Whether the protected body `b` of a `try` is that of a `with` whose
`__exit__` takes its error (#1821). -/
def leavingBody (b : List Stmt) : Bool := b matches [.ifElse (.call "$leaving" []) ..]

/-- Only the protected body of a handler gains permission to raise.
An `else` follows a normal exit. A
handler starts from what the error edges of its body leave, and cannot
be reached when none does (`onEdge`); an `else` and a handler send their
own edges to the clause around them (#1593). A handler that is there only if
an error of the body reaches it, as `optional` says, is not checked
otherwise: that of a `with` (#1821). Where the function raises or a `try` stands
around the `with`, the other ways out of the body count too (`checkEnds`). -/
def checkGuarded (c : Expr) (raises optional : Bool) (body clause : CheckM Unit) : CheckM Unit := do
  let s0 ← get
  if c == .call "$try" [] then
    set { s0 with tries := { depth := s0.vars.length, cleanup := false, optional } :: s0.tries, raises := true }
    body
    let s1 ← get
    let caught := (s1.tries.head?.map (·.raised)).getD []
    let inside := { s0 with handling := true, caught := reachingEdges caught }
    let phantom := s1.tries.head?.any (·.phantom)
    restoreKeeping (if caught.isEmpty && phantom then phantomOf inside
      else onEdge inside (joinErrors caught))
    modify fun s => { s with tries := s.tries.drop 1 }
    if !caught.isEmpty || phantom || !optional then clause
    if optional && s0.live && (raises || s0.tries.any fun c => !c.cleanup && !c.optional) then
      checkEnds s0 (s1.tries.head?.bind (·.ends)) clause
    restoreKeeping { joinStates s1 (← get) with raises := s0.raises, handling := s0.handling, caught := s0.caught }
  else
    body
    let s1 ← get
    modify fun s => { s with tries := s.tries.drop 1, raises }
    clause
    modify fun s => { s with tries := s1.tries.take 1 ++ s.tries, live := s.live && s1.live, raises := s0.raises }

/-- Checks a case of a `match`, `body`, and the cases after it, `rest`,
which start from what the case leaves where it fails, joined, and cannot
be reached when it never does (#1810). -/
def checkCases (body rest : CheckM Unit) : CheckM Unit := do
  let s0 ← get
  set { s0 with next := some s0.vars.length, failures := none }
  body
  let s1 ← get
  restoreKeeping { onEdge s0 s1.failures with next := s0.next }
  modify ({ · with failures := s0.failures })
  rest
  restoreKeeping { joinStates s1 (← get) with next := s0.next }

/-- Start a new statement with no operand changes; none waits for an
operation then, as each is made by its operation's last step (`operation`).
An error edge still marked leaves first (`leaveEdge`). Give each call-rooted place the same static alias information as a
reference binding; the value of a call that a hidden variable holds is
typed as the call. Probing a result reads no argument and records no
change. A call that does not resolve is diagnosed at its own position by
`indicesOf` or `typePlace`, after earlier operands. -/
def prepareRefs (prog : Program) (s : Stmt) : CheckM Unit := do
  leaveEdge prog
  if s matches .whileLoop .. && (← get).phantom then modify phantomOf
  modify fun st => { st with changes := .empty }
  for (x, e) in s.refCalls do
    let e := if let .temp _ v := e then v else e
    let t := (← operandTy prog e).getD .unknown
    let (origins, m) ← match ← locOf prog e with
      | some loc => pure loc
      | none => pure ([], ← searchReceiver prog e)
    bindReference prog x e t origins m
    if let .method q "__getitem__" _ := e then
      if let some u ← operandTy prog (.place q) then
        if isPointer u then requireWhole u

mutual
/-- Checks the statement `s` of the function `sig`. A statement that holds
no block is checked by `checkSimple`; an `if` and a loop check their
conditions and their blocks. Edges ruled out by a literal condition
(`canTake`) start dead. They contribute no flow error, break, continue
or initialization to a join, but all their names and types are checked.
A loop's body is checked from the state its test leaves. The state at
its next test joins those that the end of
its body and its `continue` statements leave; the state after the loop
joins the state that its test leaves when it fails, the first time or
once the body has run, with those that its `break` statements leave
(#276). The other edges of the body's passes join (`joinTries`). The `else` of a
`try` is typed after its handlers. The copy
of a cleanup for a way out is checked when that way is (`State.path`). A body with no `break` or `continue` of its own
(`blockOwnExits`) has nothing to join, and its loop is checked without
them, as it was before #276: the soundness proofs of the fragments, whose
bodies have none, follow that rule. -/
def checkStmt (prog : Program) (sig : FunDecl) (s : Stmt) : CheckM Unit :=
  match s with
  | .ifElse c thenBlock elseBlock => do
    if guardedHead c then
      if let some w := wayOf c then
        if (← get).path == some w then checkScope prog sig thenBlock else checkScope prog sig elseBlock
      else if c == .call "$finally" [] then
        checkFinally prog sig (checkScope prog sig thenBlock) (checkScope prog sig elseBlock)
      else if c == .call "$leaving" [] then
        checkLeaving prog sig (checkScope prog sig thenBlock) (checkScope prog sig elseBlock)
      else
        -- The normal continuation of this try inherits the surrounding
        -- permission, which may come from an outer handler.
        let allowed := (← get).raises
        let outer := if c == .call "$try" [] then { sig with raises := allowed } else sig
        let later := c == .call "$success" [] && (← get).phase == .type
        checkGuarded c sig.raises (leavingBody thenBlock) (checkScope prog outer thenBlock)
          (unless later do checkScope prog sig elseBlock)
        if c == .call "$try" [] && (← get).phase == .type then checkElse prog sig thenBlock
    else if c == casesHead then
      checkCases (checkScope prog sig thenBlock) (checkScope prog sig elseBlock)
    else do
      checkCond prog c
      let s0 ← get
      set (s0.taking c true)
      checkScope prog sig thenBlock
      let s1 ← get
      restoreKeeping (s0.taking c false)
      checkScope prog sig elseBlock
      checkJoinEnds prog s1 (← get)
      restoreKeeping (joinStates s1 (← get))
  | .whileLoop c body =>
    if blockOwnExits body then do
      let pre ← get
      checkCond prog c
      let s0 ← get
      set { s0.taking c true with loop := some s0.vars.length, breaks := none, continues := none }
      checkScope prog sig body
      let e1 ← get
      let s1 := joinWithEdge e1 e1.continues
      checkLoop pre s1
      let head := { pre with vars := List.zipWith joinMay pre.vars s1.vars,
                             stale := union pre.stale s1.stale }
      if s1.live && head != pre then
        set head
        checkCond prog c
        let c1 ← get
        set { c1 with loop := some c1.vars.length, breaks := none, continues := none }
        checkScope prog sig body
        let e2 ← get
        let s2 := joinWithEdge e2 e2.continues
        let exit := if s2.live then { c1 with vars := List.zipWith joinMay c1.vars s2.vars } else c1
        set (joinWithEdge (joinWithEdge (exit.taking c false) e1.breaks) e2.breaks)
        modify fun s => { s with tries := joinTries e1.tries e2.tries }
      else
        set (joinWithEdge (s0.taking c false) e1.breaks)
        modify fun s => { s with tries := e1.tries }
      modify fun s => { s with events := e1.events }
    else do
      let pre ← get
      checkCond prog c
      let s0 ← get
      set (s0.taking c true)
      checkScope prog sig body
      let s1 ← get
      checkLoop pre s1
      let head := { pre with vars := List.zipWith joinMay pre.vars s1.vars,
                             stale := union pre.stale s1.stale }
      if s1.live && head != pre then
        set head
        checkCond prog c
        let c1 ← get
        checkScope prog sig body
        let s2 ← get
        set (if s2.live then { c1 with vars := List.zipWith joinMay c1.vars s2.vars } else c1)
        modify fun s => { s with tries := joinTries s1.tries s2.tries }
      else
        set s0
        modify fun s => { s with tries := s1.tries }
      modify fun s => { s.taking c false with events := s1.events }
  | s => checkSimple prog sig s

/-- Checks the block of the `else` of a `try`, whose first block is `b` if it
has one. -/
def checkElse (prog : Program) (sig : FunDecl) : List Stmt → CheckM Unit
  | s :: _ => checkElseOf prog sig s
  | [] => pure ()

@[inherit_doc checkElse]
def checkElseOf (prog : Program) (sig : FunDecl) : Stmt → CheckM Unit
  | .ifElse c _ more => if c == .call "$success" [] then checkScope prog sig more else pure ()
  | _ => pure ()

/-- Checks the block `b` as a scope of its own. -/
def checkScope (prog : Program) (sig : FunDecl) (b : List Stmt) : CheckM Unit := do
  let n := (← get).vars.length
  checkBlock prog sig b
  endScope prog n

/-- Checks the statements of a block in order. -/
def checkBlock (prog : Program) (sig : FunDecl) : List Stmt → CheckM Unit
  | [] => pure ()
  | s :: rest => do
    prepareRefs prog s
    checkStmt prog sig s
    checkBlock prog sig rest
end

/-- A block checks its head after resetting the operand history, then
checks its tail. -/
theorem checkBlock_cons (prog : Program) (sig : FunDecl) (s : Stmt) (rest : List Stmt) :
    checkBlock prog sig (s :: rest) =
      (do
        prepareRefs prog s
        checkStmt prog sig s
        checkBlock prog sig rest) := by
  simp only [checkBlock]

/-- The empty block succeeds without changing the state. -/
theorem checkBlock_nil (prog : Program) (sig : FunDecl) :
    checkBlock prog sig [] = pure () := by
  simp only [checkBlock]

/-- An expression statement is validated as a simple statement. -/
theorem checkStmt_expr (prog : Program) (sig : FunDecl) (e : Expr) :
    checkStmt prog sig (.expr e) = checkSimple prog sig (.expr e) := by
  simp [checkStmt]

end MojoGrimoire.Check
