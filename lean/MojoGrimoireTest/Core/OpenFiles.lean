import MojoGrimoire.Core.OpenFiles

/-!
Tests of `MojoGrimoire.Core.OpenFiles` and `MojoGrimoire.Core.Pipes`: copies of descriptors, pipes and
what `flush=True` does (#2509). The rules are checked by the probes of `tests/sweep/file-descriptors/`
and `tests/sweep/pipes/`.
-/

namespace MojoGrimoireTest.Core.OpenFiles

open MojoGrimoire.Core

private def start : MojoGrimoire.Core.System := { files := #[(["a"], "hello".toUTF8)], directories := [["d"]] }

private def bind {α β : Type} : Answer α → (α → Answer β) → Answer β
  | .done a, k => k a
  | .failed e, _ => .failed e
  | .outside w, _ => .outside w

/-- What `act` gives, or the number of its error. -/
private def result {α : Type} (act : Answer α) : α ⊕ Nat := match act with
  | .done a => .inl a
  | .failed e => .inr e.number
  | .outside _ => .inr 0

private def both : OpenMode := { reads := true, writes := true }

private def text (r : Answer (ByteArray × MojoGrimoire.Core.System)) : String ⊕ Nat :=
  result (bind r fun (b, _) => .done (String.fromUTF8! b))

-- The three numbers of the start are ordinary ones.
#guard result (bind (start.closeFile 1) fun s => bind (s.openFile "a" both) fun (n, _) => .done n) == .inl 1
#guard result (bind (start.closeFile 0) fun s => .done (s.entry (devicePlace ++ ["stdin"]) == .missing)) == .inl true
#guard result (bind (start.duplicate 1 0 false) fun (n, s) => .done (n, (s.opened.lookup n).map (·.target))) ==
  .inl (3, some (.output 1))

-- A copy shares the position, and a second opening does not.
#guard text (bind (start.openFile "a" both) fun (d, s) => bind (s.duplicate d 7 false) fun (n, s) =>
  bind (s.read d 2) fun (_, s) => s.read n 9) == .inl "llo"
#guard text (bind (start.openFile "a" both) fun (d, s) => bind (s.openFile "a" both) fun (n, s) =>
  bind (s.read d 2) fun (_, s) => s.read n 9) == .inl "hello"
#guard result (bind (start.duplicate 9 0 false) fun (n, _) => .done n) == .inr 9

-- A pipe gives each byte once, and ends once nobody can write to it.
private def piped (act : Nat → Nat → MojoGrimoire.Core.System → Answer (ByteArray × MojoGrimoire.Core.System)) :=
  text (let ((one, other), s) := start.makePipe true true; act one other s)

#guard (start.makePipe true true).1 == (3, 4)
#guard piped (fun r w s => bind (s.write w "abc".toUTF8) fun s => bind (s.read r 2) fun (_, s) => s.read r 9) == .inl "c"
#guard piped (fun r _ s => s.read r 1) == .inr 0
#guard piped (fun r w s => bind (s.closeFile w) fun s => s.read r 1) == .inl ""
#guard piped (fun r w s => bind (s.closeFile r) fun s => bind (s.write w "a".toUTF8) fun s => s.read w 1) == .inr 32
#guard piped (fun r w s => bind (s.write r "a".toUTF8) fun s => s.read w 1) == .inr 9

/-- The sizes of the writes that a new pipe takes, one after the other, before one has to wait. -/
private def taken (sizes : List Nat) : Nat :=
  (sizes.foldl (fun (n, p) k => match p.bind (·.put ⟨Array.replicate k 0⟩) with
    | some q => (n + 1, some q)
    | none => (n, none)) (0, some ({} : Pipe))).1

-- What fills no page of its own goes to the last page only if all of it fits.
#guard taken [65536, 1] == 1
#guard taken (List.replicate 20 4095) == 16
#guard taken (List.replicate 40 2048) == 32
#guard taken (List.replicate 40 2049) == 16

-- `flush=True` makes a file append from then on.
#guard text (bind (start.openFile "a" both) fun (d, s) => bind (s.write d "J".toUTF8) fun s =>
  bind ((s.flushFile d).write d "!".toUTF8) fun s => bind (s.openFile "a" both) fun (n, s) => s.read n 9) == .inl "Jello!"
#guard text (bind (start.openFile "a" both) fun (d, s) => bind (s.write d "J".toUTF8) fun s =>
  bind (s.write d "!".toUTF8) fun s => bind (s.openFile "a" both) fun (n, s) => s.read n 9) == .inl "J!llo"

end MojoGrimoireTest.Core.OpenFiles
