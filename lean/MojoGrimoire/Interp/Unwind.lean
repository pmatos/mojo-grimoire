import MojoGrimoire.Interp.Args

/-!
Loading the operands of an operation when a load may raise. The getter of a
subscript read late runs once every operand is evaluated. If it raises, the
operation never takes the values that its other operands have made, so they
are destroyed before the error goes on (#782). Some are not destroyed yet
(#1489): what the same literal has already loaded, and what a literal
outside a call made. A pending subscript whose getter never ran gives up
what its index made.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- Values constructed while preparing an operand. An unbuilt
literal owns only the temporaries its elements have already made, oldest
first. Do not load a place or run a pending getter during unwinding. -/
def searchTemps : Operand → List Value
  | .val v => [v]
  | .literal os _ _ => os.flatMap searchTemps
  | _ => []

/-- Leaves `v` to die once the parameters of the function where the error
stands have died, or at once if no parameter is to die (`unwindStep`). -/
def defer (v : Value) : EvalM Unit :=
  modify fun m => { m with deferred := m.deferred ++ [v] }

/-- Runs `x`. If it raises, runs `release` before the error goes on, with
the stack budget that `x` had. -/
def releasing {α : Type} (release : EvalM Unit) (x : EvalM α) : EvalM α := do
  let depth := (← get).depth
  tryCatch x fun
    | s@(.raised ..) => do
      modify ({ · with depth })
      release
      throw s
    | s => throw s

/-- Runs the body `x` of the function `fd`. An error of another type than `fd`
raises leaves as one of that type, which the function of the program for this
conversion makes of it (`convertName`, #1918). -/
def leavingAs {α : Type} (prog : Program) (fd : FunDecl) (call : FunDecl → List Arg → EvalM Result)
    (x : EvalM α) : EvalM α := do
  let depth := (← get).depth
  tryCatch x fun
    | s@(.raised v t) => do
      let u := Check.raisedTy prog fd
      let t := if t == builtinErrorType then Check.errorTy prog else t
      match Check.findFun prog (convertName t u) with
      | none => throw s
      | some conversion => do
        modify ({ · with depth })
        let r ← call conversion [.value v]
        throw (.raised r.owned (if u == Check.errorTy prog then builtinErrorType else u))
    | s => throw s

/-- Release search temporaries before propagating a failed lookup or
a raise from one of the bounds. -/
def dropOnRaise {α : Type} (drop : Value → EvalM Unit) (ts : Thunk (List Value)) (action : EvalM α) :
    EvalM α :=
  releasing (do ts.get.forM drop) action

/-- Reads `xs` with `load` by `rank`, as `loadFirst` does, `stage` included. If
a load raises, destroys what the loads before it made, the last one first,
with `dropLoaded`, then what the evaluation of the others made, from the last
one, with `dropPending`, a staged one as its getter left it. -/
def loadOrRelease {α β : Type} (rank : α → Nat) (load : α → EvalM β)
    (dropLoaded : α → β → EvalM Unit) (dropPending : α → EvalM Unit) (xs : List α)
    (turns : List Nat := []) (stage : α → EvalM (Option α) := fun _ => pure none) :
    EvalM (List β) := do
  let order := inTurn turns xs.zipIdx
  let mut out : Array (Option β) := xs.toArray.map fun _ => none
  let mut staged : Array (Option α) := xs.toArray.map fun _ => none
  let mut made : List (α × β) := []
  for r in [0, 1, 2, 3] do
    for (x, i) in order do
      let now := if rank x == r then (if r == 1 then none else some x)
        else if r == 2 then (staged[i]?).bind id else none
      let release := do
        made.forM fun (x, y) => dropLoaded x y
        let pending := ((xs.zipIdx.zip out.toList).filter (·.2.isNone)).reverse
        pending.forM fun ((x, i), _) => dropPending ((staged[i]?).bind id |>.getD x)
      if rank x == r && r == 1 then
        match ← releasing release (stage x) with
        | some y => staged := staged.set! i (some y)
        | none =>
          let y ← releasing release (load x)
          out := out.set! i (some y)
          made := (x, y) :: made
      else if let some x := now then
        let y ← releasing release (load x)
        out := out.set! i (some y)
        made := (x, y) :: made
  pure (out.toList.filterMap id)

/-- Destroys the temporary `r` of a subscript read late passed `mut`, which
is not stored back, and then the temporaries `made` of its index, the last
made first, those that are left (#1582). -/
def dropBack (destroy : Value → EvalM Unit) (r : Ref) (made : List Ref) : EvalM Unit :=
  (r :: made.reverse).forM fun t => destroyRef t destroy (ifPresent := true)

/-- Writes back the temporaries of the subscripts read late passed `mut`,
the last argument first, once the call returns (#222, #1582): each reads its
index again and stores its value, into the base of an element of an `Int`
or through the setter of a subscript of a struct. A setter that raises
leaves its temporary and the temporaries of its index to be destroyed
then (`dropBack`), before those of the arguments it did not reach. -/
def writeBacks (destroy : Value → EvalM Unit) : List Arg → EvalM Unit
  | [] => pure ()
  | a :: as => do
    writeBacks destroy as
    if let .tempWith r back made := a then releasing (dropBack destroy r made) back

/-- Destroys the argument `a` that a call was to take: a value or the
temporary that holds it, that of a subscript read late passed `mut`
included (`dropBack`), and no place. -/
def dropArg (destroy : Value → EvalM Unit) : Arg → EvalM Unit
  | .value v => destroy v
  | .temp r => do destroy (← readRef r)
  | .tempWith r _ made => dropBack destroy r made
  | .place _ => pure ()

/-- Runs the call `x` that takes the arguments `as`; if it raises, destroys
the temporaries of its subscripts read late passed `mut`, which it does not
store back, in reverse order of creation (#1582): each one's, the last
argument's first, then the temporaries of their indices, the last made
first. -/
def releasingBacks {α : Type} (destroy : Value → EvalM Unit) (as : List Arg) (x : EvalM α) :
    EvalM α :=
  let backs := as.filterMap fun | .tempWith r _ made => some (r, made) | _ => none
  releasing ((backs.reverse.map (·.1) ++ (backs.flatMap (·.2)).reverse).forM fun t =>
    destroyRef t destroy (ifPresent := true)) x

mutual
/-- Destroys what the evaluation of the pending argument `p` made, the last
made first (`searchTemps`), the arguments of a getter not yet run
included (#1593). -/
def dropPendingArg (destroy : Value → EvalM Unit) : Pending → EvalM Unit
  | .arg a => dropArg destroy a
  | .load o | .copy o | .temp o _ | .literal o _ _ | .mutLate o _ => dropOperandTemps destroy o
  | .move _ => pure ()

/-- Destroys what the evaluation of the operand `o` made, the last made first. -/
def dropOperandTemps (destroy : Value → EvalM Unit) : Operand → EvalM Unit
  | .getter _ args .. => dropPendingArgs destroy args
  | o => (searchTemps o).reverse.forM destroy

/-- Destroys what the evaluation of the pending arguments `ps` made, the last first. -/
def dropPendingArgs (destroy : Value → EvalM Unit) : List Pending → EvalM Unit
  | [] => pure ()
  | p :: ps => do dropPendingArgs destroy ps; dropPendingArg destroy p
end

/-- The arguments of a call read from `ps`, by `Pending.rank`, which releases
what the call has made if a getter raises, the getter of a subscript read
late passed `mut` included. `call` calls the getter of an argument that is
read, not copied, in the first round (`loadFirst`). -/
def loadPending (load : Pending → EvalM Arg) (destroy : Value → EvalM Unit)
    (ps : List Pending) (turns : List Nat := [])
    (call : GetterCall) : EvalM (List Arg) :=
  let stage := fun
    | Pending.load o => do pure ((← stageWith call o).map .load)
    | _ => pure none
  if ps.any fun p => p.rank ≤ 1 || p matches .mutLate .. then
    loadOrRelease Pending.rank load (fun _ => dropArg destroy) (dropPendingArg destroy) ps
      turns stage
  else loadFirst Pending.rank load ps turns stage

/-- Leaves the temporaries of `env` that the evaluation of `e` filled to die (`defer`), the last
filled first, those that are left. -/
def deferTemps (env : Env) (e : Expr) : EvalM Unit :=
  (fillOrder (tempsIn e)).reverse.forM fun
    | .var x => do
      if let some b := env.lookup x then if b.owned then destroyRef b.ref defer (ifPresent := true)
    | _ => pure ()

/-- Leaves what the evaluation of the argument `a` made to die (`defer`): what its pending form `p`
holds, then its temporaries (`deferTemps`). -/
def deferMade (env : Env) : Pending × Expr → EvalM Unit
  | (p, a) => do dropPendingArg defer p; deferTemps env a

/-- Evaluates `es` in order with `operand`. If one raises, what those
before it made dies, the last made first (`searchTemps`), each before the temporaries of its evaluation (`deferTemps`), after the
parameters (`defer`, #1593). -/
def operandsReleasing (env : Env) (operand : Expr → EvalM Operand) (es : List Expr) : EvalM (List Operand) :=
  go es []
where
  /-- The operands of `es`, after those made so far, `made`, the last first. -/
  go : List Expr → List (Operand × Expr) → EvalM (List Operand)
    | [], made => pure (made.reverse.map (·.1))
    | e :: rest, made => do
      let o ← releasing (made.forM fun (o, e) => do (searchTemps o).reverse.forM defer; deferTemps env e) (operand e)
      go rest ((o, e) :: made)

/-- Evaluate the operands of a fieldwise initializer in order and load
them by field rank, and by their `turns`, in whose order `sd` has its fields
(`calleeStruct`). `load` reads one for a field of the type given. Narrow the values as they enter the struct. A getter
whose field takes no copy is called with `call`, as a call's is. -/
def fieldwiseValue (prog : Program) (env : Env) (sd : StructDecl) (operand : Expr → EvalM Operand)
    (load : Ty → Operand → EvalM Value) (destroy : Value → EvalM Unit) (args : List Expr)
    (call : GetterCall) (turns : List Nat) : EvalM Value := do
  let os ← operandsReleasing env operand args
  let trivial := (← get).trivial
  let ranked := os.zipWith (fun o (_, t) =>
    (o, fieldRank prog trivial sd.name o t, Check.copiedField prog trivial t, t)) sd.fields
  let vs ← loadOrRelease (·.2.1) (fun x => load x.2.2.2 x.1) (fun _ => destroy)
    (fun x => (searchTemps x.1).reverse.forM destroy) ranked turns
    (stage := fun x => do
      if x.2.2.1 then pure none else pure ((← stageWith call x.1).map (·, 2, false, x.2.2.2)))
  pure (.struct sd.name (inTurn turns (sd.fields.zip vs) |>.map fun ((x, _), v) => (x, v.narrow)))

end MojoGrimoire.Interp
