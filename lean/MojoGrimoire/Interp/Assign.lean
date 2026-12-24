import MojoGrimoire.Interp.Prepare

/-!
An assignment's target: the indices of an assigned place, evaluated
before its value, and the store into an element of an `Int`, through the
temporary of an element of an `Int` that holds it (#1582).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The place `p` with each of its indices replaced by its value, which
`index` evaluates, outermost first, as the compiler does before it
evaluates an assigned value (#205). Once an index is evaluated, `locate`
locates the element it names, so that an index out of bounds stops the
run there, before any index after it is evaluated. The offset of a pointer,
`p[unsafe_offset=i]`, is evaluated before the value too (#1822). An assignment
locates the element again once its value is evaluated. -/
def fixIndices (index : Expr → EvalM Int) (locate : Place → EvalM Ref) : Place → EvalM Place
  | .var x => pure (.var x)
  | .deref x (.method q "$offset" [i]) => do
    pure (.deref x (.method (← fixIndices index locate q) "$offset" [.int (← index i)]))
  | .deref x e => pure (.deref x e)
  | .field q f => do pure (.field (← fixIndices index locate q) f)
  | .index q i => do
    let q ← fixIndices index locate q
    let p := Place.index q (.int (← index i))
    let _ ← locate p
    pure p
  | .transferred q => do pure (.transferred (← fixIndices index locate q))

/-- The value `e` of an assignment with the drops of its target place `p`
replaced by drops of the place `q` that the indices name once they are
evaluated: an assignment evaluates its indices once, so the value it builds
in place destroys the element they name, not a place evaluated again
(#309). Only the value's own drops change, not those of its operands. -/
def locatedDrops (p q : Place) : Expr → Expr
  | .withDrops e pre early post =>
    .withDrops (locatedDrops p q e) (pre.map fun r => if r == p then q else r)
      (early.map fun r => if r == p then q else r) (post.map fun r => if r == p then q else r)
  | e => e

/-- A list of places keeps its places when each is replaced by `p` if it is
`p`. -/
theorem mapTarget (p : Place) (ps : List Place) :
    (ps.map fun r => if r == p then p else r) = ps := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, ih]
    by_cases hb : (r == p) = true
    · have hr : r = p := (Place.beq_iff r p).mp hb
      subst hr
      simp
    · simp [hb]

/-- An assignment whose indices name its own place keeps its value's
drops. -/
theorem locatedDrops_self (p : Place) (e : Expr) : locatedDrops p p e = e := by
  match e with
  | .withDrops e pre early post =>
    simp only [locatedDrops, locatedDrops_self p e, mapTarget p pre, mapTarget p early,
      mapTarget p post]
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .call _ _ | .method _ _ _
  | .unary _ _ | .binary _ _ _ | .list _ _ | .listInit _ _ | .temp _ _ | .funRef _
  | .callValue _ _ _ => rfl
termination_by structural e

/-- The assignment `p = e` of the variables `env`, which `store` writes:
the indices of `p` evaluated first, outermost first (`fixIndices`), then
the value, whose drop of `p` names the evaluated place (`locatedDrops`),
then `p` located again, as the compiler does (#205); into the element of an
`Int`, the `Int` located and the index evaluated as an operand first, then
the value, a literal of one `Int` built at once, and both read as the
operands of a setter, the value first (`loadFirst`, with `call` for the
getters), the index checked against 1 (#127, #1582). When that `Int` is
itself an element of an `Int`, `q[j][i]`, at any depth, it is read late into
a temporary once the value and the index are read, which takes the value
and is stored back after `j` is read again (`storeElem`, #1582).
`locate`, `operand`, `load` and `eval` locate a place, evaluate an operand,
read it and evaluate an expression, and `value` evaluates the value, which
initializes the place where it stands
(`MojoGrimoire.Interp.standingOperand`, #1397). -/
def assignTo (prog : Program) (env : Env) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (load : Operand → EvalM Value) (eval : Expr → EvalM Value)
    (value : Expr → EvalM Value) (call : GetterCall) (store : Value → Ref → EvalM Unit)
    (p : Place) (e : Expr) : EvalM Unit := do
  -- A write through an alias needs the part of its referent that it writes
  -- on entry, whose other parts may have died (#917). An in-place
  -- initializer on the right can legitimately destroy it before the store.
  let (x, fields) := splitPlace p
  if (env.lookup x).any (·.alias) then
    -- Locate the field prefix with the same steps as the write, including
    -- a list length, without evaluating any subscript twice.
    let r ← locate (partPlace x fields)
    -- Memory of the program's own may have held no value so far.
    unless ← inMemory r do discard (readRef r (elements := false))
  match intElem prog env p with
  | some (q, i) => do
    let base ← intElemBase prog env (fun p => do pure (.ref (← locate p))) operand q
    let o ← operand i
    let w ← if e matches .list .int [_] then .val <$> value e else operand e
    let [v, k] ← loadFirst Operand.rank load [w, o] (stage := stageWith call)
      | stuck "two operands"
    storeElem load store (pure ()) base (← asInt k) v
  | none => do
    let q ← fixIndices (fun i => do asInt (← eval i)) locate p
    let v ← value (locatedDrops p q e)
    store v (← locate q)

end MojoGrimoire.Interp
