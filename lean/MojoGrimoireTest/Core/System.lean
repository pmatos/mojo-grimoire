import MojoGrimoire.Core.OpenFiles

/-!
Tests of `MojoGrimoire.Core.System`. The operations on files were compared
with those of Linux on 1,500 random sequences, 56,280 operations (#1907);
these are the cases that tell the rules apart.
-/

namespace MojoGrimoireTest.Core.System

open MojoGrimoire.Core

/-- A directory with the files `a` and `d/b`, and the empty directory `e`. -/
private def start : MojoGrimoire.Core.System :=
  { files := #[(["a"], "ab\ncd".toUTF8), (["d", "b"], "hello".toUTF8)], directories := [["d"], ["e"]],
    input := "one\n\ntwo".toUTF8, environment := [("X", "1")] }

private def reading : OpenMode := { reads := true }

private def making : OpenMode := { writes := true, creates := true, truncates := true }

/-- What `path` gives when it is opened: a descriptor or the number of an
error. -/
private def opening (path : String) (access : OpenMode := reading) : Nat ⊕ Nat :=
  match start.openFile path access with
  | .done (n, _) => .inl n
  | .failed e => .inr e.number
  | .outside _ => .inr 0

-- Every name but the last leads to a directory.
#guard ["a", "./d//b", "e/../a", "d", "."].all (opening · == .inl 3)
#guard ["", "no", "no/a", "no/../a", "d/no"].all (opening · == .inr 2)
#guard ["a/", "a/b", "a/.", "a/.."].all (opening · == .inr 20)
-- The surroundings do not say what lies outside the directory, but every system has
-- `/dev/null`, and none has the directory `/a`.
#guard ["/etc/passwd", "../a", "d/../../a"].all (opening · == .inr 0)
#guard opening "/dev/null" == .inl 3
#guard opening "/a" == .inr 2
-- A file is made in a directory that is there.
#guard opening "d/new" making == .inl 3
#guard opening "no/new" making == .inr 2
#guard ["d", "d/", "new/", "a/"].all (opening · making == .inr 21)

/-- What `act` leaves of the bytes it reads and the files, or the number of
its error. -/
private def after (act : MojoGrimoire.Core.System → Answer (ByteArray × MojoGrimoire.Core.System)) :
    (String × List String) ⊕ Nat :=
  match act start with
  | .done (b, s) => .inl (String.fromUTF8! b, s.files.toList.map fun f => String.fromUTF8! f.2)
  | .failed e => .inr e.number
  | .outside _ => .inr 0

private def bind {α β : Type} : Answer α → (α → Answer β) → Answer β
  | .done a, k => k a
  | .failed e, _ => .failed e
  | .outside w, _ => .outside w

/-- Opens `path`, writes `text` at `offset` and reads all that follows. -/
private def written (access : OpenMode) (path text : String) (offset : Nat) :=
  after fun s => bind (s.openFile path access) fun (d, s) => bind (s.seek d offset .start) fun (_, s) =>
    bind (s.write d text.toUTF8) fun s => s.read d 100

#guard written { reads := true, writes := true } "d/b" "XY" 1 == .inl ("lo", ["ab\ncd", "hXYlo"])
#guard written { reads := true, writes := true } "d/b" "XY" 6 == .inl ("", ["ab\ncd", "hello\x00XY"])
#guard written { reads := true, writes := true, appends := true } "d/b" "XY" 1 == .inl ("", ["ab\ncd", "helloXY"])
#guard written reading "d/b" "XY" 1 == .inr 9
#guard written { writes := true } "d/b" "XY" 1 == .inr 9

-- Lines and bytes are read from the same position.
#guard (after fun s => bind (s.readLine 0) fun (_, s) => bind (s.readLine 0) fun (b, s) =>
  bind (s.read 0 2) fun (c, s) => bind (s.readLine 0) fun (e, s) => .done (b ++ c ++ e, s)) ==
  .inl ("\ntwo", ["ab\ncd", "hello"])
#guard (after fun s => bind (s.read 0 100) fun (_, s) => s.readLine 0) == .inl ("", ["ab\ncd", "hello"])
#guard (after fun s => bind (s.openFile "d" reading) fun (d, s) => s.read d 1) == .inr 21
#guard (after fun s => s.read 7 1) == .inr 9
#guard (after fun s => bind (s.openFile "a" reading) fun (d, s) => bind (s.seek d (-1) .fromEnd) fun (_, s) =>
  s.read d 9) == .inl ("d", ["ab\ncd", "hello"])
#guard (after fun s => bind (s.openFile "a" reading) fun (d, s) => bind (s.seek d (-1) .here) fun (_, s) =>
  s.read d 9) == .inr 22

-- A closed descriptor is the next one to be given.
#guard match bind (start.openFile "a" reading) fun (_, s) => bind (s.openFile "a" reading) fun (_, s) =>
    bind (s.closeFile 3) fun s => s.openFile "a" reading with
  | .done (n, _) => n == 3
  | _ => false
#guard match start.makeDirectories "e/x/y" with
  | .done s => s.entry ["e", "x", "y"] == .directory && s.entry ["e", "x"] == .directory
  | _ => false

#guard start.variable? "X" == some "1" && start.variable? "Y" == none
#guard ((start.setVariable "X" "2" false).bind (·.variable? "X")) == some "1"
#guard ((start.setVariable "X" "2" true).bind (·.variable? "X")) == some "2"
#guard ((start.unsetVariable "X").map (·.variable? "X")) == some none
#guard ["", "A=B"].all fun x => (start.setVariable x "2" true).isNone && (start.unsetVariable x).isNone

end MojoGrimoireTest.Core.System
