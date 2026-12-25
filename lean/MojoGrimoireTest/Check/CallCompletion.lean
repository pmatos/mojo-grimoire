import MojoGrimoire.Check.CallPlan

/-!
Call completion through the ordinary and saved-origin paths. These checks
pin the full result and state, along with errors whose priority depends
on the order of cleanup, transfers, changes and result validation.
-/

namespace MojoGrimoireTest.Check.CallCompletion

open MojoGrimoire.Core MojoGrimoire.Check

private def getter : Name := methodCallee "Box" "__getitem__"

private def prog : Program :=
  { structs := [⟨"Box", [], .explicit, false, none, none,
      [⟨"__getitem__", [], .int, [], none, false⟩,
       ⟨"__setitem__", [], .noneType, [], none, false⟩], [], false, [], false, [], false, [], []⟩],
    funs := [⟨"f", [], .int, [], none, false⟩] }

private def binding (x : Name) (t : Ty) : VarState :=
  ⟨x, t, .owned, [], [], [[]], [], []⟩

private def xs : Place := .var "xs"
private def ys : Place := .var "ys"
private def n : Place := .var "n"
private def element : Place := .index ys (.int 0)

private def start : State :=
  { vars := [binding "xs" (.list .int), binding "ys" (.list .int), binding "n" .int,
      ⟨"r", .int, .alias [element] [("ys", [.listElem])] true false, [], [], [[]], [], []⟩],
    live := true, stale := [], changes := .empty, resolved := [] }

private def moved (x : Name) (s : State) : State :=
  { s with vars := s.vars.map fun v => if v.name == x then
      { v with uninit := [[]], moved := [[]], held := [] } else v }

private def sig : Signature := ⟨none, [], .int, none, false⟩

private def same (a b : Except CheckError (Ty × State)) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

private def both (s : State) (asRef late : Bool) (f : Name) (signature : Signature)
    (args : List Expr) (marks : Probe.Marks) (expected : Except CheckError (Ty × State)) : Bool :=
  same ((finishCall prog asRef late f signature args marks).run s) expected &&
  same (((Probe.prepareArgs prog s args).finish asRef late f signature marks).run s) expected

-- Calls record an event only during instantiation; other state stays intact.
#guard both start false false "f" sig [] [] (.ok (.int, start))
#guard both { start with phase := .type } false false "f" sig [] []
  (.ok (.int, { start with phase := .type }))
#guard both { start with phase := .inst } false false "f" sig [] []
  (.ok (.int, { start with phase := .inst, events := [.call "f"] }))

-- A consumed argument becomes empty; a mutable list argument invalidates
-- its element aliases and extends the change log after the transfer.
private def taking : Signature :=
  { sig with params := [⟨.owned, "a", .list .int⟩, ⟨.mutable, "b", .list .int⟩] }
private def taken : State :=
  { moved "xs" start with stale := ["r"], changes := ChangeLog.empty.push ("ys", []) }

#guard both start false false "f" taking [.transfer xs, .place ys] [([xs], 0), ([ys], 0)]
  (.ok (.int, taken))
#guard both { start with phase := .inst } false false "f" taking
  [.transfer xs, .place ys] [([xs], 0), ([ys], 0)]
  (.ok (.int, { taken with phase := .inst, events := [.call "f"] }))

-- A literal's cleanup runs before transfers. A failed captured read
-- precedes that cleanup, and a repeated destruction fails at the second drop.
private def literal (ps : List Place) : Expr :=
  .withDrops (.list (.array .int 1) [.int 1]) [] [] ps

#guard both start false false "f" sig [literal [n]] [([], 0)]
  (.ok (.int, moved "n" start))
#guard both start false false "f" taking [.transfer (.var "consumed"), literal [.var "cleanup"]] []
  (.error (.unknownVariable "cleanup"))
#guard both start false false "f" sig [literal [n, n]] [] (.error (.uninitializedUse n))
#guard both start false false "f" sig [literal [.var "cleanup"]] [([.var "captured"], 0)]
  (.error (.unknownVariable "captured"))

-- An Int element temporary is rechecked after the call's own changes.
private def intElement : Place := .index element (.int 0)
private def changing : Signature :=
  { sig with params := [⟨.mutable, "a", .int⟩, ⟨.mutable, "b", .list .int⟩] }

#guard both start false false "f" changing [.place intElement, .place ys]
  [([intElement], 0), ([ys], 0)] (.error (.invalidatedReference intElement))

-- Returned references are copied only for value use. Cleanup errors
-- take priority over a result's implicit-copy rejection.
private def reference : Signature := { sig with result := .list .int, origin := some [] }

#guard both start false false "f" reference [] [] (.error (.implicitCopy (.list .int)))
#guard both start true false "f" reference [] [] (.ok (.list .int, start))
#guard both start false false "f" reference [literal [.var "cleanup"]] []
  (.error (.unknownVariable "cleanup"))

-- Nested getter cleanup is delayed only when the enclosing call is
-- itself a deferred getter. An ordinary call still loads it with late set.
private def pending : Expr :=
  .list (.array .int 1) [.withDrops (.call getter []) [] [] [n]]

#guard both start false false getter sig [pending] [] (.ok (.int, moved "n" start))
#guard both start false true getter sig [pending] [] (.ok (.int, start))
#guard both start false true "f" sig [pending] [] (.ok (.int, moved "n" start))

-- The shared interface runs changed-place discovery once, in the state
-- left by cleanup and transfers, before changes or instantiation. Its
-- state effects are preserved too.
private def observedChanges : CheckM (List Place) := do
  let a ← lookup "xs"
  let b ← lookup "n"
  let s ← get
  unless a.uninit == [[]] && b.uninit == [[]] && s.changes.length == 0 && s.events.isEmpty do
    throw (.unknownVariable "completion-order")
  if s.standing then throw (.duplicate "changed")
  modify ({ · with standing := true })
  pure [ys, n]

private def observedState : State :=
  { moved "n" taken with
    phase := .inst, standing := true, events := [.call "f"],
    changes := (ChangeLog.empty.push ("ys", [])).push ("n", []) }

#guard same ((finishCallWith prog false false "f" taking [.transfer xs, literal [n]] []
  observedChanges).run { start with phase := .inst }) (.ok (.int, observedState))

-- A discovery error precedes validation of the returned reference; an
-- earlier cleanup failure prevents discovery from running at all.
#guard same ((finishCallWith prog false false "f" reference [] []
  (throw (.unknownVariable "changed"))).run start) (.error (.unknownVariable "changed"))
#guard same ((finishCallWith prog false false "f" sig [literal [.var "cleanup"]] []
  (throw (.unknownVariable "changed"))).run start) (.error (.unknownVariable "cleanup"))

end MojoGrimoireTest.Check.CallCompletion
