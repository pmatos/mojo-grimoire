import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Soundness.InitializerCall

/-!
The two reads of an initializer's result. Exercise a bare return inside
control flow, a recursive value return reading the old receiver, and an
incomplete receiver at a reachable exit.
-/

namespace MojoGrimoireTest.Soundness.InitializerCall

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

private def plain : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Empty"⟩], .noneType,
    [.whileLoop (.bool false) [.ifElse (.bool true) [.ret none] [.pass]]], none⟩

example : initReturns plain = plain := initReturns_of_noValueReturn plain (by simp [plain, noValueReturn])

private def box (body : String) : String :=
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "    var m: Int\n\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        self.n = n\n" ++ body ++
  "\ndef readBox(p: Box) -> Int:\n" ++
  "    return p.n * 10 + p.m\n" ++
  "\ndef main():\n" ++
  "    print(readBox(Box(2)), readBox(Box(4)))\n"

private def outcome (text : String) : Option (Sum CheckError Outcome) := do
  let p ← (parse text).toOption.bind SourceProgram.ofCore?
  match checkSource p with
  | .error r => return .inl r.error
  | .ok ir => return .inr (runMain ir.core 1000)

#guard outcome (box ("        self.m = self.n + 1\n" ++
  "        if n == 4:\n" ++
  "            return Box(self.m)\n")) == some (.inr (.finished ["23 56"]))

#guard outcome (box ("        if n == 4:\n" ++
  "            self.m = self.n + 1\n" ++
  "            return\n")) == some (.inl (.uninitializedAtExit "self"))

private def mixed : String :=
  "@fieldwise_init\n" ++
  "struct Seed(Movable):\n" ++
  "    var n: Int\n" ++
  "\n" ++
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "\n" ++
  "    def __init__(out self, seed: Seed, mut n: Int):\n" ++
  "        n = n + seed.n\n" ++
  "        self.n = n + 1\n" ++
  "\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.n\n" ++
  "\n" ++
  "def main():\n" ++
  "    var n: Int = 3\n" ++
  "    print(readBox(Box(Seed(7), n)), n)\n"

#guard outcome mixed == some (.inr (.finished ["11 10"]))

private def flagInit : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Flag"⟩], .noneType,
    [.assign (.field (.var "self") "set") (.bool true)], none⟩

private def flagDecl : StructDecl :=
  ⟨"Flag", [("set", .bool)], .none, false, some flagInit, none, [], [], false, []⟩

private def sample : Program :=
  ⟨[flagDecl], [⟨"main", [], .noneType, [], none⟩], []⟩

#guard (checkProgram sample).toOption.isSome

private def receiver (loc : Nat) : Env :=
  [("self", ⟨⟨loc, []⟩, false, .struct "Flag", false⟩)]

private def complete : Value := .struct "Flag" [("set", .bool true)]

private theorem setFlag {m : Machine} {loc : Nat}
    (slot : m.store[loc]? = some (.struct "Flag" [("set", .uninit)])) (k : Nat) :
    Executes (execStmt sample k false (receiver loc) (.assign (.field (.var "self") "set") (.bool true)))
      m (fun env store => env = receiver loc ∧ store = m.store.setIfInBounds loc complete) := by
  cases k with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    have lookup : (receiver loc).lookup "self" = some ⟨⟨loc, []⟩, false, .struct "Flag", false⟩ := rfl
    have target := placeRef_fields (prog := sample) lookup m (.field (.var "self") "set") [.field "set"] n rfl
    have value : ReadOnly (evalExpr sample n (receiver loc) (.bool true)) m (.bool true) :=
      fun _ => readBool ..
    simp only [assignTo, splitPlace, splitPlace.indexed, lookup, Bool.false_eq_true, ite_false, MojoGrimoire.Interp.intElem,
      fixIndices, locatedDrops_self, pure_bind, bind_assoc]
    apply value.bindExec
    apply target.bindExec
    let r : Ref := ⟨loc, [.field "set"]⟩
    apply (inspectPart (m := m) (r := r) slot (w := .uninit) rfl).bindExec
    have writes : Executes (writeRef r (.bool true)) m
        (fun _ store => store = m.store.setIfInBounds loc complete) := by
      intro depth
      rw [writeRun (r := r) (m := {m with depth}) (v' := complete) slot rfl]
      exact ⟨rfl, rfl⟩
    apply writes.bind
    intro _ _ held
    exact Executes.pure ⟨rfl, held⟩

/-- Prove the body obligation for a field assignment and exercise the
construction theorem at every fuel, including both reads of the result. -/
example {m : Machine} {env : Env} {vars : List VarState} {n : Nat}
    (ok : checkProgram sample = .ok ()) (calls : SafeCalls sample n)
    (frame : ScalarFrame sample m.store vars env) :
    Executes (evalCall sample (n + 1) env (.call "Flag" []) [] [] [] false) m
      (fun r store => (∃ v, r = .value v ∧ WholeValue sample (.struct "Flag") v) ∧
        Overwrites env m.store store) := by
  apply evalInitializer (sd := flagDecl) (fd := flagInit) (vars := vars) (env := env)
    (args := []) (params := []) ok rfl rfl rfl (by simp)
    ⟨rfl, by simp, by simp, by simp, .nil, by simp [MutChangeable, mutNames]⟩ calls _ frame
  intro k _ t rest loc blank cells _ slot ready empty
  have none : rest = [] := List.eq_nil_of_length_eq_zero cells.length
  subst rest
  have value : blank = .struct "Flag" [("set", .uninit)] := by
    have lookup : findStruct sample flagDecl.name = some flagDecl := rfl
    cases ready.typed with
    | uninit leaf => exact absurd rfl (leaf _)
    | scalar scalar => cases scalar
    | emptyStruct found noFields =>
      rw [lookup] at found
      cases found
      cases noFields
    | struct found fields =>
      rw [lookup] at found
      cases found
      cases fields with
      | cons head tail =>
        cases tail
        cases head with
        | uninit => rfl
        | scalar typed => cases typed; cases empty
  subst blank
  have done : ReceiverPathReady sample (.struct "Flag") [] complete :=
    ⟨.struct (sd := flagDecl) rfl (.cons (.scalar (.bool true)) .nil),
      fun _ h => (initializedPath_not_blank complete _ rfl h).elim⟩
  let result := t.store.setIfInBounds loc complete
  rw [initReturns_of_noValueReturn flagInit (by simp [flagInit, noValueReturn])]
  change Executes (runBody sample k false (receiver loc) flagInit.body) t _
  refine (runBody_of_block (post := fun env store => env = receiver loc ∧ store = result)
    (done := fun store => store = result) (ret := fun _ _ => False) k ?_ ?_).weaken ?_
  · rintro (_ | fuel) _
    · exact Executes.out _ _
    · simp only [flagInit, execBlock]
      apply (setFlag slot fuel).noReturn.bind
      rintro _ u ⟨rfl, held⟩
      cases fuel with
      | zero => exact Executes.out _ _
      | succ _ => exact Executes.pure (post := fun env store => env = receiver loc ∧ store = result) ⟨rfl, held⟩
  · rintro (_ | fuel) _ _ _ ⟨rfl, held⟩
    · exact Executes.out _ _
    · exact Executes.nested 1 (Executes.pure held)
  · rintro _ _ (⟨_, rfl⟩ | impossible)
    · exact ⟨_, done, Confined.refl _ _, by simp [Borrowed]⟩
    · exact impossible.elim

end MojoGrimoireTest.Soundness.InitializerCall
