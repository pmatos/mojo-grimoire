import MojoGrimoire.Interp.Unwind

/-!
What `print`, `String` and `write` do with their arguments: each is evaluated and read, then
writes its text. When one of them raises, nothing is written, and the values that the arguments
before it made die, the last made first (#1593).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The values that a call writes, once they are evaluated: a text that the
program holds, or a value with whether a literal made it, or none when it is
only read. -/
abbrev Written := String ⊕ (Value × Option Bool)

/-- The arguments `args` of a `print`, each with the text that it is or the operand that it gave, which `os`
holds in order. -/
def withTexts : List Expr → List Operand → List (Expr × (String ⊕ Operand))
  | .str t :: as, os => (.str t, .inl t) :: withTexts as os
  | a :: as, o :: os => (a, .inr o) :: withTexts as os
  | _, _ => []

/-- The arguments of `print`, `String` or a `write`, given `operand`, which
evaluates an operand, and `load`, which reads one: the
operands are evaluated in order and then read (`loadFirst`, with `call`
for the getters), a place without a copy of the value in it. A view owns none
of the elements that it shows. If one raises, what the others made dies, the
last made first (`operandsReleasing`, `loadOrRelease`). -/
def writtenArgs (env : Env) (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) : EvalM (List Written) := do
  let os := withTexts args (← operandsReleasing env operand (args.filter fun a => !a matches .str _))
  let late := fun | (_, Sum.inr (o : Operand)) => o.rank | (_, .inl _) => 2
  let read : Expr × (String ⊕ Operand) → EvalM Written := fun
    | (_, .inl t) => pure (Sum.inl t)
    | (_, .inr (.loc r)) => do pure (.inr ((← shownList (← readRef r)).narrow, none))
    | (_, .inr o) => do
      let made ← load o
      let v := (← shownList made).narrow
      pure (.inr (v, if made matches .view .. then none else some (o matches .literal ..)))
  let stage : Expr × (String ⊕ Operand) → EvalM (Option (Expr × (String ⊕ Operand))) := fun
    | (a, .inr o) => do pure ((← stageWith call o).map fun o => (a, .inr o))
    | (_, .inl _) => pure none
  if os.any (late · == 1) then
    loadOrRelease late read
      (fun (a, _) v => do if let .inr (v, some _) := v then defer v
                          deferTemps env a)
      (fun (a, o) => do if let .inr o := o then (searchTemps o).reverse.forM defer
                        deferTemps env a) os (stage := stage)
  else loadFirst late read os (stage := stage)

/-- The values among `vs` that the arguments made, temporaries that die once
their text is written (#1333), in the order in which they were made: a literal
is built once every argument is evaluated. -/
def writtenTemps (vs : List Written) : List Value :=
  let made (literal : Bool) := vs.filterMap fun
    | .inr (v, some l) => if l == literal then some v else none
    | _ => none
  made false ++ made true

/-- The value `v` as what is written of it: a text that the program holds is
one. -/
def Written.value : Written → Value
  | .inl t => .string t
  | .inr (v, _) => v

/-- Render the arguments of `String` separately (`writtenArgs`): each
writes its text, with `call` for the writers of structs (`writtenText`), to a
writer of the kind `sink`. For a `String` they are all counted first, and written
through a buffer if the text gets long (`countedLong`), but a t-string alone is
not counted (`TextLayout.single`). Also what the arguments gave. -/
def writtenParts (env : Env) (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) (sink : Sink) :
    EvalM ((String → String → String) × List Written) := do
  let (layout, args) := splitLayout args
  let vs ← writtenArgs env operand load args call
  let long ← if sink != .text then pure true else
    if layout.any (·.single args) then pure false else countedLong call 0 (vs.map Written.value)
  let parts ← vs.mapM fun v => writtenText call (if long && sink == .text then .buffer else sink) v.value
  let written (sep stop : String) := (layout.getD {}).text sep stop parts
  pure (written, vs)

/-- The descriptor that a `print` writes to, and whether it flushes it, given what an argument
that says so gave (`MojoGrimoire.Parse.outputSource`): 1 where none does. -/
def Written.output : Option Written → Nat × Bool
  | some (.inr (.struct _ [(_, .int d), (_, .bool flush)], _)) => (numberOf d, flush)
  | _ => (1, false)

/-- Writes the arguments of a `print` as a line (`writeLine`), with
a space between them and a line feed after the last where no argument gives these. Gives
what the arguments gave. -/
def writtenLine (env : Env) (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) : EvalM (List Written) := do
  let (layout, args) := splitLayout args
  let layout := layout.getD {}
  let vs ← writtenArgs env operand load args call
  let (d, flush) := Written.output (layout.output.bind (vs[·]?))
  let flush := flush || (Written.output (layout.flush.bind (vs[·]?))).2
  writeLine call d ((layout.order (.inl " ") (.inl "\n") vs).map Written.value)
  if flush then discard (onSystem fun s => .done ((), s.flushFile d))
  pure vs

/-- Ends a `print`, a `String` or a `write` that gives `v` once its text is written. The values that its
arguments gave are `vs`, after `k` arguments that made none. What the arguments made dies, then the
places of `drop`, and `finish` ends the call. Where an argument of `args` filled hidden variables too, `finish` destroys all
of it, the last made first, as for any call (`madeBy`): a literal was made after the others. -/
def endWritten (call : GetterCall) (args : List Expr) (k : Nat) (vs : List Written) (drop : EvalM Unit)
    (finish : List Pending → EvalM Value → List Arg → EvalM Unit) (v : Value) : EvalM Unit := do
  if args.all fun a => (tempsIn a).isEmpty then
    destroyWritten call (writtenTemps vs)
    drop
    finish [] (pure v) []
  else
    drop
    let as ← (List.replicate k (Sum.inl "") ++ vs).mapM fun (v : Written) => match v with
      | .inr (v, some literal) => do
        let a := Arg.temp (← alloc v)
        pure (if literal then Pending.temp (.val .none) else .arg a, a)
      | _ => pure (Pending.arg (.value .none), Arg.value .none)
    finish (as.map (·.1)) (pure v) (as.map (·.2))

end MojoGrimoire.Interp
