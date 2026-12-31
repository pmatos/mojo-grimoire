import MojoGrimoire.Interp.AtEnd
import MojoGrimoire.Interp.Threads
import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Elab.Program

/-!
Running a program as the compiler would: check it, elaborate it, and call
`main`. The outcome is what the conformance suite compares with the
compiler's: the class of error that rejects a program, or the lines a run
prints and how the run ends. A run is bounded by its fuel and by the depth
of its calls (`maxDepth`), so that every run ends with a result.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- Rejection precedes execution. A run can finish, fail or reach
an operation whose value puts it outside the subset. Each retains
the lines printed up to that point. -/
inductive Outcome where
  | rejected (r : Rejection)
  | finished (output : List String)
  | failed (e : RunError) (output : List String)
  | outside (what : String) (output : List String)
  deriving BEq

/-- The lines of the texts printed, of which the last may not have ended. -/
def printedLines (texts : List String) : List String :=
  let lines := (String.join texts).splitOn "\n"
  if lines.getLast? == some "" then lines.dropLast else lines

/-- The text that the texts printed make, whole, so that it shows whether the
last line has its end (#1740). -/
def printedText (texts : List String) : List String := [String.join texts]

/-- The levels of the depth of calls that a run may take at once, for the
steps of evaluation under way, unless the caller gives another bound: a
run that would take more stops with `outOfFuel` (`nested`, #246). The measured recursive paths used less than half of
the default 1 GiB native stack. See the interpreter decision page for
measurement coverage. A stack made smaller with `LEAN_STACK_SIZE_KB`, or `main` run on the process
stack with `LEAN_MAIN_USE_THREAD=0`, can overflow first. -/
def maxDepth : Nat := 2700000

/-- What C still keeps of its output comes out at the end, to what has the number 1 by then: the
text, if that is the output of the program, and the surroundings after it. What cannot be written is lost, but a pipe
that nobody can read ends the program there, and one with no room keeps it waiting (#2509): the result is then the
signal and no longer `result`. A run that stops in the middle writes nothing at its end. -/
def lastOutput (result : Except Signal Result) (s : System) : Except Signal Result × List String × System :=
  if s.foreign.output.isEmpty || !endsInOrder result then (result, [], s) else
  match ((s.opened.lookup 1).map (·.target) : Option OpenTarget) with
  | some (.output _) => match String.fromUTF8? s.foreign.output with
    | some text => (result, [text], s)
    | none => (.error (.outside "bytes on an output that are no UTF-8"), [], s)
  | _ => match s.write 1 s.foreign.output with
    | .done s => (result, [], s)
    | .failed .brokenPipe => (.error (.error (.exited brokenPipeStatus)), [], s)
    | .failed _ => (result, [], s)
    | .outside what => (.error (.outside what), [], s)

/-- Where C keeps no output, a run ends as it did. -/
theorem lastOutput_none (result : Except Signal Result) {s : System} (none : s.foreign.output.isEmpty = true) :
    lastOutput result s = (result, [], s) := by
  simp [lastOutput, none]

/-- Runs `main` of an elaborated program in the surroundings `system` with
`fuel`, its steps of evaluation nested at most `depth` levels deep, and gives
as its output what `parts` makes of the texts printed, and the surroundings
that it leaves. -/
def runMainIn (prog : Program) (system : System) (fuel : Nat) (depth : Nat := maxDepth)
    (parts : List String → List String := printedLines) : Outcome × System :=
  let prog := prog.indexed
  match findFun prog "main" with
  | none => (.failed (.stuck "no main") [], system)
  | some fd =>
    let (result, m') := runs prog fd fuel system #[]
    let s := m'.system.getD {}
    let (result, last, s) := lastOutput result s
    (outcome result (parts (m'.output.toList ++ last)), s)
where
  /-- Runs `main`, the function `fd`, after the output `output`, and again as often as the program
  starts itself, at most `n` times. -/
  runs (prog : Program) (fd : FunDecl) : (n : Nat) → System → Array String → Except Signal Result × Machine
    | n, system, output =>
      let m : Machine :=
        ⟨#[], output, depth, Thunk.mk fun _ => trivialStructs prog.structs, none, [], some system, .ofStructs prog.structs prog.decorators, {}⟩
      let (result, m) := finishRun prog fuel (fuel + 1) (runThreads prog fuel (callFun prog fuel fd []) m)
      match n, result with
      | n + 1, .error .restarted => runs prog fd n (m.system.getD {}) m.output
      | _, _ => (result, m)
  /-- How a run ends whose output is `output`. -/
  outcome (result : Except Signal Result) (output : List String) : Outcome :=
    match result with
    | .ok _ => .finished output
    | .error (.outside what) => .outside what output
    | .error (.raised (.error msg) _) => .failed (.raised msg) output
    | .error (.raised ..) => .failed (.stuck "an error of another type leaves main") output
    | .error (.error (.exited code)) => if code % 256 == 0 then .finished output else .failed (.exited code) output
    | .error (.error e) => .failed e output
    | .error (.returned _) => .failed (.stuck "a return outside a call") output
    | .error .restarted => .failed .outOfFuel output
    | .error (.exited _) => .failed (.stuck "a loop exit outside a loop") output

/-- A run that does not start the program again is one run. -/
theorem runMainIn.runs_once {fuel depth : Nat} {prog : Program} {fd : FunDecl} {n : Nat} {system : System}
    {output : Array String} {r : Except Signal Result × Machine}
    (one : finishRun prog fuel (fuel + 1) (runThreads prog fuel (callFun prog fuel fd [])
      ⟨#[], output, depth, Thunk.mk fun _ => trivialStructs prog.structs, none, [], some system,
        .ofStructs prog.structs prog.decorators, {}⟩) = r)
    (ends : r.1 ≠ .error .restarted) : runMainIn.runs fuel depth prog fd n system output = r := by
  unfold runMainIn.runs
  dsimp only
  rw [one]
  split
  · next h => exact absurd h ends
  · rfl

/-- Runs `main` of an elaborated program with nothing around it. -/
def runMain (prog : Program) (fuel : Nat) (depth : Nat := maxDepth) : Outcome :=
  (runMainIn prog {} fuel depth).1

/-- What the run `r` gives, unless it finished with a part of a character on an
output (`System.unfinished`), which is then no text (#1821). -/
def wholeOutput (r : Outcome × System) : Outcome × System :=
  match r with
  | (.finished output, s) =>
    (if s.unfinished.isEmpty then .finished output else .outside "a part of a character at the end of an output" output, s)
  | r => r

/-- Checks a program, elaborates it and runs it in the surroundings `system`
with `fuel`, its steps of evaluation nested at most `depth` levels deep, and
gives its output (`runMainIn`) and the surroundings that it leaves. -/
def runIn (prog : Program) (system : System) (fuel : Nat) (depth : Nat := maxDepth)
    (parts : List String → List String := printedLines) : Outcome × System :=
  match checkedElaboration prog with
  | .error r => (.rejected r, system)
  | .ok ir => wholeOutput (runMainIn ir system fuel depth parts)

/-- Checks a program, elaborates it and runs it with nothing around it. -/
def run (prog : Program) (fuel : Nat) (depth : Nat := maxDepth) : Outcome :=
  match checkedElaboration prog with
  | .error r => .rejected r
  | .ok ir => runMain ir fuel depth

/-- Runs a program as `run` does, but gives the text that it prints whole
(`printedText`). -/
def runText (prog : Program) (fuel : Nat) (depth : Nat := maxDepth) : Outcome :=
  (runIn prog {} fuel depth printedText).1

/-- The steps of an expression statement. A proof reaches `execStmt` through
this lemma rather than by unfolding it (ADR-2026-12-04-1042). A place on a
line of its own is resolved without a copy or move. Any other expression
is evaluated and its caller destroys an owned value. A reference belongs
to what it points into. -/
theorem execStmt_expr (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (e : Expr) :
    execStmt prog fuel refs env (.expr e) = (match fuel with
      | 0 => fail .outOfFuel
      | n + 1 => nested 1 (match e with
        | .place p | .transfer p => do let _ ← placeResult prog n env p; pure env
        | e => do destroy prog n (← evalResult prog n env e true).owned; pure env)) := by
  cases fuel <;> simp [execStmt] <;> rfl

/-- An expression statement that is a place only resolves it. -/
theorem execStmt_expr_place (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (p : Place) :
    execStmt prog fuel refs env (.expr (.place p)) = (match fuel with
      | 0 => fail .outOfFuel
      | n + 1 => nested 1 (do let _ ← placeResult prog n env p; pure env)) := by
  cases fuel <;> simp [execStmt] <;> rfl

/-- With a positive budget, an expression statement that is a place
only resolves the place. -/
theorem execStmt_expr_place_succ (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (p : Place) :
    execStmt prog (fuel + 1) refs env (.expr (.place p)) =
      nested 1 (do let _ ← placeResult prog fuel env p; pure env) := by
  cases fuel <;> simp [execStmt] <;> rfl

/-- An expression statement that is `p^` only resolves `p`, so it moves nothing. -/
theorem execStmt_expr_transfer (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (p : Place) :
    execStmt prog fuel refs env (.expr (.transfer p)) = (match fuel with
      | 0 => fail .outOfFuel
      | n + 1 => nested 1 (do let _ ← placeResult prog n env p; pure env)) := by
  cases fuel <;> simp [execStmt] <;> rfl

/-- An expression statement that is neither a place nor `p^` evaluates its
expression, and destroys what its caller owns: a value, but not a reference,
which belongs to what it points into. -/
theorem execStmt_expr_other (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) {e : Expr}
    (place : ∀ p, e ≠ .place p) (transfer : ∀ p, e ≠ .transfer p) :
    execStmt prog fuel refs env (.expr e) = (match fuel with
      | 0 => fail .outOfFuel
      | n + 1 => nested 1 (do
        destroy prog n (← evalResult prog n env e true).owned; pure env)) := by
  cases e <;> cases fuel <;> simp_all [execStmt] <;> rfl

end MojoGrimoire.Interp
