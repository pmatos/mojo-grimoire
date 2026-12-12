import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoireTest.Soundness.Fragments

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

private def pairProgram (body main : String) (extra : String := "") : String :=
  "def bump(mut n: Int) -> Int:\n" ++
  "    n = n + 1\n" ++
  "    return n\n\n" ++ extra ++
  "struct Pair(Movable):\n" ++
  "    var first: Int\n" ++
  "    var last: Int\n" ++
  "\n" ++
  "    def __init__(out self, mut x: Int):\n" ++
  "        self.first = " ++ body ++
  "\n" ++
  "def show(p: Pair) -> Int:\n" ++
  "    return p.first * 10 + p.last\n" ++
  "\n" ++
  "def main():\n" ++ main

private def effects (first : String) (extra : String := "") (last : String := "bump(x)")
    (after : String := "") : String :=
  pairProgram (first ++ "\n        x = x + 2\n        self.last = " ++ last ++ "\n" ++ after)
    ("    var x: Int = 3\n" ++
     "    var y: Int = show(Pair(x))\n" ++
     "    print(y, x)\n") extra

-- A construction in main must be admitted by the same grammar as the
-- functions it calls. The original fragment stays fieldwise.
private def shared (text : String) : Bool :=
  ((parse text).toOption.bind SourceProgram.ofCore?).any fun p =>
    decide (OpFunctions p.core) && !decide (StructFunctions p.core) && decide (StructFunctions.v1 p.core)

private def outcome (text : String) : Option (Sum CheckError Outcome) := do
  let p ← (parse text).toOption.bind SourceProgram.ofCore?
  match checkSource p with
  | .error r => return .inl r.error
  | .ok ir => return .inr (runMain ir.core 1000)

#guard shared (effects "x + bump(x)")
#guard outcome (effects "bump(x)") == some (.inr (.finished ["47 7"]))
#guard outcome (effects "x + bump(x)") == some (.inr (.finished ["87 7"]))
#guard outcome (effects "plus(bump(x))" "def plus(n: Int) -> Int:\n    return n + 1\n\n") ==
  some (.inr (.finished ["57 7"]))
#guard outcome (effects "both(x, x)" "def both(mut n: Int, mut m: Int) -> Int:\n    return n + m\n\n") ==
  some (.inl (.argumentExclusivity (.var "x")))

private def mix := "def mix(a: Int, b: Int, c: Int) -> Int:\n    return a + b + c\n\n"

#guard outcome (effects "bump(x)" mix "mix(self.first, bump(x), self.first + 1)") ==
  some (.inr (.finished ["56 7"]))
#guard outcome (effects "bump(x)" mix "mix(self.first, bump(x), self.last + 1)") ==
  some (.inl (.uninitializedUse (.field (.var "self") "last")))

private def loopEffects := effects "bump(x)" mix "self.first" (
  "        while x < 9:\n" ++
  "            self.last = mix(self.first, bump(x), self.last)\n" ++
  "        if self.last > 12:\n" ++
  "            self.first = self.last\n")

#guard shared loopEffects
#guard outcome loopEffects == some (.inr (.finished ["440 9"]))

-- Even a false condition commits the change to x.
#guard outcome (effects "bump(x)" mix "self.first" (
  "        if bump(x) > 7:\n" ++
  "            self.last = x\n")) == some (.inr (.finished ["44 7"]))

-- The negative input returns on the third iteration of the first loop.
-- Distinct assignments after each return detect unintended fallthrough.
private def exercise (body : String) :=
  let one := "    y = show(Pair(x))\n    print(y, x)\n"
  outcome (pairProgram ("x\n" ++ body)
    ("    var x: Int = 0\n    var y: Int = show(Pair(x))\n    print(y, x)\n" ++
     "    x = 1\n" ++ one ++ "    x = 2\n" ++ one ++ "    x = 4\n" ++ one ++
     "    x = -1\n" ++ one))

private def early (fill : String) := exercise (
  "        if bump(x) == 1:\n" ++ fill ++
  "            return\n" ++
  "        while x < 4:\n" ++
  "            if x == 2:\n" ++
  "                self.last = self.first\n" ++
  "                return\n" ++
  "            x = bump(x)\n" ++
  "        if x == 4:\n" ++
  "            self.last = x\n" ++
  "        else:\n" ++
  "            self.last = 8\n" ++
  "            return\n" ++
  "        self.first = self.last\n")

#guard early "            self.last = x\n" == some (.inr (.finished ["1 1", "11 2", "44 4", "48 5", "-11 2"]))
#guard early "" == some (.inl (.uninitializedAtExit "self"))

#guard exercise (
  "        while x < 4:\n" ++
  "            if x == 2:\n" ++
  "                self.last = self.first\n" ++
  "                return\n" ++
  "            else:\n" ++
  "                self.last = bump(x)\n" ++
  "                return\n" ++
  "        self.last = 9\n") == some (.inr (.finished ["1 1", "12 2", "22 2", "49 4", "-10 0"]))

-- Both returns skip the final write. An unreachable write is still typed.
private def afterReturn (value : String) := outcome (pairProgram (
  "bump(x)\n        self.last = x\n" ++
  "        if x == 4:\n            return\n            x = " ++ value ++ "\n" ++
  "        else:\n            self.last = bump(x)\n            return\n" ++
  "        x = x + 1\n") (
  "    var x: Int = 3\n    var y: Int = show(Pair(x))\n    print(y, x)\n" ++
  "    y = show(Pair(x))\n    print(y, x)\n"))

#guard afterReturn "bump(x)" == some (.inr (.finished ["44 4", "56 6"]))
#guard afterReturn "True" == some (.inl (.typeMismatch .int .bool))

private def readAfter (body : String) := outcome (box (body ++ "        self.n = self.m\n"))

private def oneArm := "        if n == 4:\n            self.m = self.n + 1\n"

#guard readAfter (oneArm ++ "        else:\n            self.m = self.n + 2\n") ==
  some (.inr (.finished ["44 55"]))
#guard readAfter oneArm == some (.inl (.uninitializedUse (.field (.var "self") "m")))
#guard readAfter ("        while self.n > 2:\n" ++
  "            self.m = self.n\n" ++
  "            self.n = 2\n") == some (.inl (.uninitializedUse (.field (.var "self") "m")))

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

#guard shared mixed
#guard outcome mixed == some (.inr (.finished ["11 10"]))

private def nested (first : String) : String :=
  "@fieldwise_init\n" ++
  "struct Inner(Movable):\n" ++
  "    var a: Int\n" ++
  "    var b: Int\n" ++
  "\n" ++
  "struct Box(Movable):\n" ++
  "    var payload: Inner\n" ++
  "    var n: Int\n" ++
  "\n" ++
  "    def __init__(out self, mut x: Int):\n" ++
  "        " ++ first ++ "\n" ++
  "        self.payload.b = self.payload.a\n" ++
  "        self.n = 5\n" ++
  "        self.payload.a = self.n\n" ++
  "\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.payload.a * 100 + p.payload.b * 10 + p.n\n" ++
  "\n" ++
  "def main():\n" ++
  "    var x: Int = 3\n" ++
  "    print(readBox(Box(x)), x)\n"

#guard shared (nested "self.payload = Inner(x, 0)")
#guard outcome (nested "self.payload = Inner(x, 0)") == some (.inr (.finished ["535 3"]))
#guard outcome (nested "self.payload.a = x") == some (.inl (.uninitializedAtExit "self"))
#guard outcome (nested "self.payload.a = self.payload.b") ==
  some (.inl (.uninitializedUse (.field (.field (.var "self") "payload") "b")))

-- Both paths may reach a replacement. D-0003 permits the empty/whole
-- join and rejects the same join when only one field was written.
private def joined (extra : String) : String :=
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "    var m: Int\n\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        if n >= 9:\n" ++
  "            self.n = n\n" ++
  "            self.m = self.n + 1\n" ++
  "        else:\n" ++
  "            if n == 5:\n" ++
  "                self.n = n\n" ++ extra ++
  "            return Box(n + 10)\n\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.n * 10 + p.m\n\n" ++
  "def main():\n" ++
  "    print(readBox(Box(2)), readBox(Box(5)), readBox(Box(9)))\n"

#guard shared (joined "                self.m = self.n + 1\n")
#guard shared (joined "")
#guard outcome (joined "                self.m = self.n + 1\n") == some (.inr (.finished ["133 166 100"]))
#guard outcome (joined "") == some (.inl (.partiallyDestroyed "self"))

private def replacements (middle : String) (unreachable := false) : String :=
  "struct Box(Movable):\n" ++
  "    var n: Int\n" ++
  "    var m: Int\n\n" ++
  "    def __init__(out self, n: Int):\n" ++
  "        if n == 1:\n" ++
  "            return Box(n + 1)\n" ++
  (if unreachable then "            self.n = 97\n" else "") ++
  "        self.n = n\n" ++ middle ++
  "        self.m = self.n + 1\n" ++
  "        if n == 4:\n" ++
  (if unreachable then
    "            if n == 4:\n                return Box(self.m)\n" ++
    "            else:\n                return\n            self.n = 99\n"
  else "            return Box(self.m)\n") ++
  "        if n == 6:\n" ++
  "            return Box(n + 1)\n\n" ++
  "def readBox(p: Box) -> Int:\n" ++
  "    return p.n * 10 + p.m\n\n" ++
  "def main():\n" ++
  "    print(readBox(Box(1)), readBox(Box(4)), readBox(Box(6)))\n"

#guard shared (replacements "" true)
#guard outcome (replacements "" true) == some (.inr (.finished ["23 56 78"]))
#guard shared (replacements "")
#guard outcome (replacements "") == some (.inr (.finished ["23 56 78"]))
#guard outcome (replacements "        if n == 0:\n            return Box(n + 1)\n") ==
  some (.inl (.partiallyDestroyed "self"))

/-- A copy reads the old receiver. Discharge the expression premise
and prove that the lowered return never reaches the suffix. -/
example {prog : Program} {name : Name} {loc fuel : Nat} {m : Machine} {val : Value}
    (noDeinit : NoDeinit prog) (slot : m.store[loc]? = some val)
    (whole : WholeValue prog (.struct name) val) (suffix : List Stmt) :
    Executes (execBlock prog fuel false (receiverEnv name loc [])
      (initBody [] (.ret (some (.copy (.var "self"))) :: suffix))) m
      (fun _ _ => False) (fun _ => InitializerExit prog name [] loc m.store) := by
  refine execInitializerReturn (ps := []) (by simp) noDeinit (by simp)
    (ParamCells.nil _ _) (by simp) slot (.inr whole) ?_
  intro state same n _
  simp [aliasesSelf, exprReads, placeReads] at same
  have read : ReadOnly (evalExpr prog n (receiverEnv name loc []) (.copy (.var "self"))) state val := by
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k =>
      have lookup : (receiverEnv name loc []).lookup "self" =
          some ⟨⟨loc, []⟩, false, .struct name, false⟩ := rfl
      exact ReadOnly.nested 1 ((readVariableRef lookup prog k state).bind
        (readReceiver (by rw [same]; exact slot) whole))
  exact Gives.exec ⟨_, whole, read⟩

private def copyInit : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Box"⟩, ⟨.read, "other", .struct "Box"⟩], .noneType,
    [.ret (some (.copy (.var "other")))], none⟩

private def copyBox : StructDecl :=
  ⟨"Box", [("n", .int)], .explicit, false, some copyInit, none, [], [], false, ["Copyable"]⟩

private def copies : Program :=
  ⟨[copyBox], [⟨"main", [], .noneType, [], none⟩], []⟩

#guard initializerEligible copies copyBox copyInit
#guard !StructFunctions.v1.eligible copies copyBox copyInit
#guard (checkProgram copies).toOption.isSome && (SourceProgram.ofCore? copies).isSome

/-- A direct return of a copy uses the borrowed parameter after the
conditional drop, even when it names a field of an enclosing struct. -/
example (ok : checkProgram copies = .ok ()) (fuel : Nat) :
    SafeInitializerBody copies copyBox copyInit fuel := by
  refine safeInitializerReplacement (params := [⟨.read, "other", .struct "Box"⟩])
    (e := .copy (.var "other")) (tail := []) ok rfl rfl rfl rfl ?_ ?_ ?_
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact .inr rfl
  · intro sd mem
    simp [copies] at mem
    subst sd
    rfl
  intro state env loc val input n _
  obtain ⟨b, hb⟩ := exists_zip_of_mem_left input.cells.length.symm (List.mem_singleton_self _)
  obtain ⟨named, r, w, bound, part, whole, _⟩ := input.cells.cells _ _ hb
  have whole := whole.whole (by simp)
  have unique : ((receiverEnv copyBox.name loc env).map Prod.fst).Nodup := by
    simp [receiverEnv, input.cells.names]
  have lookup := lookup_of_mem unique (List.mem_cons_of_mem _ (List.of_mem_zip hb).2)
  rw [named, bound] at lookup
  have read : ReadOnly (evalExpr copies n (receiverEnv copyBox.name loc env)
      (.copy (.var "other"))) state w := by
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k =>
      apply ReadOnly.nested 1
      apply (readVariableRef lookup copies k state).bind
      obtain ⟨_, slot, inner⟩ := Option.bind_eq_some_iff.mp part
      unfold readRef readValue
      apply (inspectPart slot inner).bind
      simp only [whole.initialized, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ReadOnly.pure _ _
  exact Gives.exec ⟨_, whole, read⟩

-- The second visit to the loop sees a possible write. With one
-- field the old receiver can end. A second blank field forbids the
-- copy at the top of the next iteration, before any subsequent write.
private def other : Param := ⟨.read, "other", .struct "Box"⟩
private def repeatLoop : Param := ⟨.read, "repeatLoop", .bool⟩
private def replaceNow : Param := ⟨.mutable, "replaceNow", .bool⟩

private def loopInit (extra : List Stmt) : FunDecl :=
  {copyInit with
    params := [⟨.out, "self", .struct "Box"⟩, other, repeatLoop, replaceNow]
    body := [
      .whileLoop (.place (.var "repeatLoop")) [
        .ifElse (.place (.var "replaceNow")) [.ret (some (.copy (.var "other")))] [],
        .assign (.field (.var "self") "n") (.int 1),
        .assign (.var "replaceNow") (.bool true)],
      .assign (.field (.var "self") "n") (.int 2)] ++ extra ++ [.ret (some (.copy (.var "self")))]}

private def looping (partialWrite : Bool) : StructDecl :=
  if partialWrite then
    {copyBox with
      fields := [("n", .int), ("m", .int)],
      init := some (loopInit [.assign (.field (.var "self") "m") (.int 3)])}
  else {copyBox with init := some (loopInit [])}

private def loops (partialWrite : Bool) : Program := {copies with structs := [looping partialWrite]}

#guard (checkProgram (loops false)).toOption.isSome && (SourceProgram.ofCore? (loops false)).isSome
#guard match checkProgram (loops true) with
  | .error r => r.error == .partiallyDestroyed "self"
  | .ok _ => false

/-- The block rule supplies the lifetime fact for both replacement
orders. The syntax includes no explicit premise about receiver safety. -/
example (ok : checkProgram (loops false) = .ok ()) (src : (loops false).IsSource) (fuel : Nat) :
    SafeInitializerBody (loops false) (looping false) (loopInit []) fuel := by
  have field : ReceiverField (loops false) (looping false).name (.field (.var "self") "n") .int :=
    ⟨by simp [fieldSteps]; rfl, by simp, by simp [typeOfPath]; rfl⟩
  refine safeSourceInitializerWrites (params := [other, repeatLoop, replaceNow])
    ⟨loops false, src⟩ ok rfl rfl rfl rfl ?_ ?_ ?_ fuel
  · intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl
  · intro sd mem
    simp [loops] at mem
    subst sd
    rfl
  · exact .loop (.atom (.param (p := repeatLoop) (by simp) rfl))
      (.branch (.atom (.param (p := replaceNow) (by simp) rfl))
        (.copy (.inr (.head _)) .nil) .nil
        (.cons field (.atom (.int 1))
          (.param (p := replaceNow) (by simp) rfl rfl (.atom (.bool true)) .nil)))
      (.cons field (.atom (.int 2)) (.copy (.inl rfl) .nil))

private def flagInit : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Flag"⟩], .noneType,
    [.assign (.field (.var "self") "set") (.bool true)], none⟩

private def flagDecl : StructDecl :=
  ⟨"Flag", [("set", .bool)], .none, false, some flagInit, none, [], [], false, []⟩

private def sample : Program :=
  ⟨[flagDecl], [⟨"main", [], .noneType, [], none⟩], []⟩

#guard (checkProgram sample).toOption.isSome

/-- Prove the body obligation for a field assignment and exercise the
construction theorem at every fuel, including both reads of the result. -/
example {m : Machine} {env : Env} {vars : List VarState} {n : Nat}
    (ok : checkProgram sample = .ok ()) (calls : SafeCalls sample n)
    (frame : ScalarFrame sample m.store vars env) :
    Executes (evalCall sample (n + 1) env (.call "Flag" []) [] [] [] false) m
      (fun r store => (∃ v, r = .value v ∧ WholeValue sample (.struct "Flag") v) ∧
        Overwrites env m.store store) := by
  have field : ReceiverField sample flagDecl.name (.field (.var "self") "set") .bool :=
    ⟨by simp [fieldSteps]; rfl, by simp, by simp [typeOfPath]; rfl⟩
  exact evalInitializerWrites (sd := flagDecl) (fd := flagInit) (params := []) ok rfl rfl rfl rfl
    (by simp) (.cons field (.atom (.bool true)) .nil)
    ⟨rfl, by simp, by simp, by simp, .nil, by simp [MutChangeable, mutNames]⟩ calls frame

end MojoGrimoireTest.Soundness.InitializerCall
