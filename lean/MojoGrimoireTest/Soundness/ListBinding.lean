import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.ScalarBind
import MojoGrimoire.Soundness.ScalarParamState
import MojoGrimoire.Soundness.ScalarCleanup

/-! Binding the same list twice, including an empty list. -/

namespace MojoGrimoireTest.Soundness.ListBinding
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def pair (u : Ty) : FunDecl :=
  ⟨"pair", [⟨.read, "a", .list u⟩, ⟨.read, "b", .list u⟩], .noneType, [], none⟩

/-- Two read-only parameters can borrow the same list from the caller.
The callee starts with a valid frame and neither parameter is owned. -/
example (prog : Program) (safe : NoDeinit prog) (fuel : Nat) (m : Machine)
    (u : Ty) (es : List Value) (loc : Nat) (slot : m.store[loc]? = some (.list es))
    (typed : LocalValue (.list u) (.list es)) :
    Executes (bindParams prog fuel (pair u).params [.place ⟨loc, []⟩, .place ⟨loc, []⟩]) m
      (fun env store => ScalarFrame prog store (funStart prog (pair u) .flow).vars env ∧
        Borrowed prog env store ∧ store[loc]? = some (.list es)) := by
  let outer : Env := [("xs", ⟨⟨loc, []⟩, true, .list u, false⟩)]
  have arg (x : Name) : ArgAt prog outer m.store ⟨.read, x, .list u⟩ (.place ⟨loc, []⟩) :=
    .inr (.inr ⟨rfl, rfl, ⟨_, .head _, rfl, rfl⟩, u, rfl, es, slot, typed⟩)
  have noOut : ∀ p ∈ (pair u).params, p.conv ≠ .out := by simp [pair]
  refine (bindParams_scalar (outer := outer) fuel m noOut rfl ?_ (by simp [pair, argLocs])
    (by simp [tempLocs]) (by simp [tempLocs]) (by simp [tempLocs])).weaken ?_
  · intro p a mem
    simp [pair] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact arg _
  · rintro env store ⟨cells, grown, -⟩
    have frame := cells.frameOf (fd := pair u) .flow (by simp [pair]) (by simp [pair]) (by simp [pair]) safe
    exact ⟨frame, frame.cleanupBindings.borrowed, grown.list slot⟩

/-- The caller's declared element type matters even when there are no elements. -/
example (prog : Program) :
    ¬ ArgAt prog [("xs", ⟨⟨0, []⟩, true, .list .bool, false⟩)] #[.list []]
      ⟨.read, "a", .list .int⟩ (.place ⟨0, []⟩) := by
  simp [ArgAt]

/-- Passing a list onward from a read-only parameter needs no fresh cell. -/
example {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {v : VarState}
    (frame : ScalarFrame prog m.store vars env) (found : vars.find? (·.name == "a") = some v)
    (read : v.access = .readOnly) (ty : v.ty = .list .bool) (init : initialized v.uninit [] = true)
    (fuel : Nat) :
    ∃ loc, ArgAt prog env m.store ⟨.read, "b", .list .bool⟩ (.place ⟨loc, []⟩) ∧
      ReadOnly (prepareArg prog (placeRef prog fuel env) (evalOperand prog fuel env)
        (evalResult prog fuel env ·) (evalResult prog fuel env ·) ⟨.read, "b", .list .bool⟩
        (.place (.var "a"))) m (.arg (.place ⟨loc, []⟩)) :=
  prepareArg_readList frame found (.inr (.inl read)) ty (.inr rfl) init fuel _ _ _ _

/-- The actual binding retains the same root for both names and allocates
no temporary, including when the argument is an empty list. -/
example (prog : Program) (u : Ty) (es : List Value) (n : Nat) :
    let m : Machine := ⟨#[.list es], #[], 0⟩
    let r : Ref := ⟨0, []⟩
    let b : Binding := ⟨r, false, .list u, false⟩
    (bindParams prog n (pair u).params [.place r, .place r]).run m =
      (.ok [("a", b), ("b", b)], m) := rfl

-- The pinned compiler gives the same output for both calls.
private def sample : String :=
  "def pair(a: List[Int], b: List[Int]):\n    print(a[0], b[1])\n\n" ++
  "def empty(a: List[Bool], b: List[Bool]):\n    print(len(a), len(b))\n\n" ++
  "def main():\n    var xs: List[Int] = [10, 20]\n    var ys = List[Bool]()\n" ++
  "    pair(xs, xs)\n    empty(ys, ys)\n    xs.append(30)\n    print(xs[2])\n"

private def outcome (text : String) : Option Outcome := do
  let p ← (MojoGrimoire.Parse.parse text).toOption
  let source ← SourceProgram.ofCore? p
  match checkSource source with
  | .error r => return .rejected r
  | .ok ir =>
    let _ ← (checkElaborated ir).toOption
    return runMain ir.core 10000

#guard outcome sample == some (.finished ["10 20", "0 0", "30"])

private def rejection (body caller : String) : Option CheckError := do
  let text := "def f(xs: List[Int]):\n    " ++ body ++ "\n\ndef main():\n    " ++ caller ++ "\n    f(ys)\n"
  let .rejected r ← outcome text | none
  return r.error

#guard rejection "print(len(xs))" "var ys = List[Bool]()" matches some (.typeMismatch ..)
#guard rejection "xs[0] = 2" "var ys: List[Int] = [1]" matches some (.immutablePlace ..)
#guard rejection "xs.append(2)" "var ys: List[Int] = [1]" matches some (.immutablePlace ..)

end MojoGrimoireTest.Soundness.ListBinding
