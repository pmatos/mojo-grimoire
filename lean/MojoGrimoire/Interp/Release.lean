import MojoGrimoire.Core.Slice
import MojoGrimoire.Interp.Unwind

/-!
Releases around expressions, including a call’s argument temporaries.

An expression that is no call or method call may hold a group of places that
die once its operands are read, before it runs, a second that dies once it
is done, and a third that dies after the temporaries it borrows end. A copy,
with or without `.copy()`, locates its source, its indices and the calls that return a reference to it
included, then runs the first group before it reads that source, and the
other two after;
every other expression reads itself first and then runs all three, which is
why the releases are separate from `MojoGrimoire.Interp.Eval`. Conditional
cleanup is here too (`dropPresent`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The expression `e` with the releases `pre`, `early` and `post` around it,
evaluated by `eval`, whose places `drop` destroys. A copied place `p` is located by
`locate p`, which gives what reads it, and runs `pre` in between. -/
def evalReleased (eval : Expr → EvalM Value) (locate : Place → EvalM (EvalM Value))
    (drop : List Place → EvalM Unit) (e : Expr) (pre early post : List Place) : EvalM Result := do
  match e with
  | .copy p | .place p =>
    let read ← locate p
    drop pre
    let v ← read
    drop (early ++ post)
    pure (.value v)
  | e =>
    let v ← eval e
    drop (pre ++ early ++ post)
    pure (.value v)

/-- The hidden places a call borrows from each explicit argument, in the
order in which that argument fills them. The callee and receiver are
separate from the arguments. -/
def callTemps (e : Expr) (post : List Place) : CallTemps :=
  let args := match e with
    | .call _ es | .method _ _ es | .callValue _ _ es => es
    | _ => []
  let isShown (a : Expr) (p : Place) := (literalShown a).any (p == .var ·)
  let hid := if post.isEmpty then [] else
    args.map fun a => (fillOrder ((tempsIn a).filter post.contains)).partition (isShown a)
  ⟨hid.map (·.2), hid.map (·.1)⟩

/-- The places `post` that die once a call is done, split into those that
die before its write-backs, when it writes back (`finishCall`), and those
that die after it otherwise. -/
def lateDrops (backs : Bool) (post : List Place) : List Place × List Place :=
  if backs then (post, []) else ([], post)

/-- Release the places that die on return, the result if discarded, the
temporaries made by the call, in reverse order of creation, and then `late`,
the places that die once a call that writes back is done, before its
write-backs (`writeBacks`, #1582). The first explicit argument has index `k`
in the full argument list, and those from it have the `turns`. -/
def finishCall (destroy : Value → EvalM Unit) (drop : List Place → EvalM Unit)
    (early late : List Place) (discard : Bool) (hid : CallTemps) (turns : List Nat)
    (k : Nat) (ps : List Pending) (res : EvalM Value) (args : List Arg) : EvalM Unit := do
  drop early
  if discard then destroy (← res)
  dropMade destroy (drop [·]) args (madeBy k hid ps turns)
  drop late
  writeBacks destroy (inTurn (turnsAfter k turns) args)

/-- What the normal end of the call `e` destroys (`finishCall`), destroyed
in the same order when its callee raises instead, after the callee's own
values and before the caller's (#1593): the places that die on return,
the temporaries the call made, the last made first, and then `late`.
Nothing is written back. The machine records that `e` raised, so that the
values that die right after its statement die next (`unwindStep`). -/
def finishRaised (destroy : Value → EvalM Unit) (drop : List Place → EvalM Unit)
    (e : Expr) (early late : List Place) (hid : CallTemps) (turns : List Nat) (k : Nat) (ps : List Pending)
    (args : List Arg) : EvalM Unit := do
  drop early
  dropMade destroy (drop [·]) args (madeBy k hid ps turns)
  drop late
  modify ({ · with raisedAt := some e })

/-- How the call `e` ends: normally (`finishCall`), or when its callee
raises (`finishRaised`), where the places `due` die after `late`. -/
def callEnds (destroy : Value → EvalM Unit) (drop : List Place → EvalM Unit) (e : Expr)
    (early late due : List Place) (discard : Bool) (hid : CallTemps) :=
  let turns := match e with | .call f _ => (calleeTurns f).1 | _ => []
  (finishCall destroy drop early late discard hid turns,
    finishRaised destroy drop e early (late ++ due) hid turns)

/-- Calls the function `fd` that `f` names with the arguments `as`, in the
order of the text, of which `k` precede those that have turns: `call` takes
the parameters and the arguments in the order of the declaration, so that
the callee binds and destroys them so, and `fin` and `raised` end the call
with those of the text. -/
def callTurned (call : FunDecl → List Arg → (Result → List Arg → EvalM Unit) →
      (List Arg → EvalM Unit) → EvalM Result) (f : Name) (k : Nat) (fd : FunDecl) (as : List Arg)
    (fin : Result → List Arg → EvalM Unit) (raised : List Arg → EvalM Unit) : EvalM Result :=
  match turnsAfter k (calleeTurns f).1 with
  | [] => call fd as fin raised
  | ts => call { fd with params := inTurn ts fd.params } (inTurn ts as) (fun r _ => fin r as)
      fun _ => raised as

/-- Conditional cleanup of the value at `r`: nothing when it holds nothing,
and the fields it holds, in order, when it is a struct partly built, as an
error out of its initializer leaves it (#1593). -/
def dropPresent (r : Ref) (destroy : Value → EvalM Unit) : EvalM Unit := do
  match ← inspectRef r with
  | v@(.struct _ fs) =>
    if v.empty || v.initialized then destroyRef r destroy true else
      writeRef r v.blank
      fs.forM fun (_, w) => unless w.empty do destroy w
  | _ => destroyRef r destroy true

end MojoGrimoire.Interp
