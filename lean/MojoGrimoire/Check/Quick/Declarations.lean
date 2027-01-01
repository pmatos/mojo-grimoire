import MojoGrimoire.Check.Block

/-!
A run of local declarations shares a table of the variables in scope
(#305). Each initializer sees the bindings before its declaration. When
the next scope consists of one new head and the same tail, inserting the
head gives its exact table, even when a name occurs twice. An initializer
that moves a value can change that tail. In that case start afresh.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

structure Locals where
  vars : List VarState
  table : Std.HashMap Name VarState
  correct : table = firstNamed VarState.name vars

def Locals.of (vars : List VarState) : Locals :=
  ⟨vars, firstNamed VarState.name vars, rfl⟩

def Locals.names (scope : Locals) : Names :=
  ⟨scope.vars, fun x => scope.table[x]?, by
    funext x
    rw [scope.correct]
    exact firstNamed_eq _ _ _⟩

/-- Compare the scope after preparing the statement. A typed discard or
an erased temporary can leave all bindings unchanged. Reuse the table
then, and extend it for one new binding. A shared list or tail compares
equal immediately. -/
def Locals.enter (prev : Option Locals) (vars : List VarState) : Locals :=
  if let some scope := prev then
    if h : @decide _ (compareVars scope.vars vars) then
      ⟨vars, scope.table, by rw [scope.correct, of_decide_eq_true h]⟩
    else if hv : vars.isEmpty then .of vars
    else if h : @decide _ (compareVars scope.vars vars.tail) then
      let v := vars.head (by simpa using hv)
      ⟨vars, scope.table.insert v.name v, by
        rw [scope.correct, of_decide_eq_true h]
        cases vars with
        | nil => contradiction
        | cons => rfl⟩
    else .of vars
  else .of vars

/-- Visibility is tested where the ordinary declaration tests it, after
validating the declared type. -/
def Names.bound (ns : Names) (s : State) (x : Name) : Bool :=
  if @decide _ (compareVars ns.vars s.vars) then (ns.find x).isSome
  else s.vars.any (·.name == x)

theorem Names.bound_eq (ns : Names) (s : State) (x : Name) :
    ns.bound s x = s.vars.any (·.name == x) := by
  unfold bound
  split
  · next h => rw [ns.correct, of_decide_eq_true h]; exact List.isSome_find?
  · rfl

/-- Even a flat initializer can use the enclosing table. -/
def initExpr (ns : Names) (prog : Program) (e : Expr) : CheckM Ty :=
  match e with
  | .call .. | .binary .. | .unary .. => fun s =>
    (prepareNamed ns prog s e).run false false none false id s
  | _ => checkExpr prog e

theorem initExpr_eq (ns : Names) (prog : Program) (e : Expr) :
    initExpr ns prog e = checkExpr prog e := by
  cases e <;> try rfl
  all_goals simp only [initExpr, Node.run_eq, checkExpr]

/-- The two searches in the input rule. Keep the validation of a duplicate's
own expression before its diagnostic, even for an indexed declaration. -/
private def inputWith (bound : State → Name → Bool) (value : Expr → CheckM Ty)
    (prog : Program) (x : Name) (t : Ty) (init : Option Expr) : CheckM Unit := do
  rejectTypeName prog t
  if openElements t then throw (CheckError.typeMismatch (.struct "AnyType") t)
  if init.isNone && (t == .unknown || leavesOrigin t) then throw (CheckError.invalidType t)
  -- A constant and an argument in brackets are checked as variables of such a name.
  if let some e := init then
    if x.startsWith "check__" && takesReference t then return ← checkConstantFunction prog t e (value e)
  if bound (← get) x then
    let own := match init with
      | some e@(.list ..) => if declarableTy prog t then checkInitValue prog t e (value e)
          else valueOwn prog e
      | some e@(.funRef _) => discard (value e)
      | some e => valueOwn prog e
      | none => pure ()
    -- A method of a value is an error only once a variable keeps it.
    let named (err : CheckError) : CheckM Unit := unless err matches .unsupportedBoundMethod _ do throw err
    typedFirst (tryCatch own named) (throw (CheckError.duplicate x))
  -- What elaboration holds a pointer in, and the library a value, may have a type that no program can write.
  unless declarableTy prog t (x.startsWith "check__" || x == "$value") || x.startsWith "%" && isPointer t do
    if let (.unknown, some e) := (t, init) then let _ ← value e
    throw (typeError prog t)
  if let some e := init then
    checkInitValue prog t e (value e)
    -- The type of a pointer names places, each of which the declaration uses. The
    -- explicit form may end one of them in the initializer, after that use.
    if holdsPointer t && !(e matches .withDrops ..) then requireTargets t false
  -- No argument of the initializer gives an origin parameter of the struct.
  if t matches .struct _ && leavesOrigin t then throw (.noMatchingInit t)

theorem inputWith_eq (ns : Names) (prog : Program) (x : Name) (t : Ty) (init : Option Expr) :
    inputWith ns.bound (initExpr ns prog) prog x t init = checkDeclInput prog x t init := by
  have bound : ns.bound = fun s x => s.vars.any (·.name == x) := funext fun s => funext (ns.bound_eq s)
  rw [bound, show initExpr ns prog = checkExpr prog from funext (initExpr_eq ns prog)]
  rfl

private def declWith (input : CheckM Unit) (x : Name) (t : Ty) (init : Option Expr) : CheckM Unit := do
  if let some e := openMember? t then throw e
  if let some f := openFunction? t then throw (.arityMismatch f 1 0)
  if isTypeValueTy t then throw (if isOriginGenerator t then .notMaterializable t else .typeAsValue x)
  input
  let us := if init.isSome then [] else [[]]
  let hs := if init.isSome then [[]] else []
  let access := match init with
    | some (.call rangeNext _) | some (.withDrops (.call rangeNext _) _ _ _) => Access.iteration
    | some (.method p "$takeFirst" _) | some (.withDrops (.method p "$takeFirst" _) _ _ _) =>
      match p with
      | .field _ f => if isHeldField f then .owned else .iteration
      | _ => .iteration
    | _ => .owned
  let access ← match init with
    | some e => if iteratorArray t then iteratorArrayAccess t e else pure access
    | none => pure access
  let caught := init matches some (.call "$caught" _)
  modify fun s =>
    let s := { s with vars := ⟨x, t, access, us, [], hs, [], []⟩ :: s.vars }
    if caught then s.holding else s

def decl (ns : Names) (prog : Program) (x : Name) (t : Ty) (init : Option Expr) : CheckM Unit :=
  declWith (inputWith ns.bound (initExpr ns prog) prog x t init) x t init

theorem decl_eq (ns : Names) (prog : Program) (x : Name) (t : Ty) (init : Option Expr) :
    decl ns prog x t init = checkDecl prog x t init := by
  rw [decl, inputWith_eq]
  rfl

def simple (ns : Names) (prog : Program) (fd : FunDecl) : Stmt → CheckM Unit
  | .decl x t init =>
    if x == "_" then checkDiscardDecl prog t init else decl ns prog x t init
  | s => checkSimple prog fd s

theorem simple_eq (ns : Names) (prog : Program) (fd : FunDecl) :
    simple ns prog fd = checkSimple prog fd := by
  funext s
  cases s with
  | decl => simp only [simple, decl_eq, checkSimple]
  | _ => rfl

/-- Only declarations need the table. Ordinary statements reset the run. -/
def statement (ns : Names) (prog : Program) (fd : FunDecl) : Stmt → CheckM Unit
  | s@(.decl ..) => simple ns prog fd s
  | s => checkStmt prog fd s

theorem statement_eq (ns : Names) (prog : Program) (fd : FunDecl) :
    statement ns prog fd = checkStmt prog fd := by
  funext s
  cases s with
  | decl => simp only [statement, simple_eq, checkStmt]
  | _ => rfl

def entering (prev : Option Locals) (s : Stmt) (vars : List VarState) : Option Locals :=
  if s matches .decl .. then some (.enter prev vars) else none

def straight (prog : Program) (fd : FunDecl) (prev : Option Locals) : List Stmt → CheckM Unit
  | [] => pure ()
  | s :: rest => do
    prepareRefs prog s
    let scope := entering prev s (← get).vars
    match scope with
    | some idx => statement idx.names prog fd s
    | none => checkStmt prog fd s
    straight prog fd scope rest

theorem straight_eq (prog : Program) (fd : FunDecl) (prev : Option Locals) (b : List Stmt) :
    straight prog fd prev b = checkBlock prog fd b := by
  induction b generalizing prev with
  | nil => rw [straight, checkBlock_nil]
  | cons s rest ih =>
    rw [straight, checkBlock_cons]
    simp only [ih, statement_eq]
    congr 1
    funext _ st
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, Except.pure, Except.bind]
    cases entering prev s st.vars <;> rfl

end MojoGrimoire.Check.Probe
