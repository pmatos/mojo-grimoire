import MojoGrimoire.Core.Links

/-!
Tests of `MojoGrimoire.Core.Links`, and of what links change in
`MojoGrimoire.Core.System` and `MojoGrimoire.Core.Directories` (#2048). The
operations were compared with those of Linux on 40 random programs of 40
operations each; these are the cases that tell the rules apart.
-/

namespace MojoGrimoireTest.Core.Links

open MojoGrimoire.Core

private abbrev S := MojoGrimoire.Core.System

/-- A directory with the file `f`, the directory `d` with the file `g`, and links:
`a` to `d`, `b` to nothing, `c` to itself, and `s` to `f/`. -/
private def start : S :=
  { files := #[(["f"], "file".toUTF8), (["d", "g"], "in d".toUTF8)], directories := [["d"]]
    links := [(["a"], "d"), (["b"], "no"), (["c"], "./c"), (["s"], "f/"), (["d", "up"], "../f")] }

/-- What is left after `acts`, one after the other. -/
private def left (acts : List (S → Answer S)) : Answer S := acts.foldlM (fun s act => act s) start

/-- The number of the error that ends `acts`: 0 if there is none, or if the
answer is not known. -/
private def error (acts : List (S → Answer S)) : Nat :=
  match left acts with
  | .failed e => e.number
  | _ => 0

/-- What `ask` says after `acts`. -/
private def asks {α : Type} [BEq α] (acts : List (S → Answer S)) (ask : S → Answer α) (a : α) : Bool :=
  match left acts >>= ask with
  | .done b => a == b
  | _ => false

private def text (path : String) (s : S) : Answer String := do
  let (d, s) ← s.openFile path { reads := true }
  let (bytes, _) ← s.read d 100
  return String.fromUTF8! bytes

private def makes : OpenMode := { writes := true, creates := true, truncates := true }

private def writes (path new : String) (s : S) : Answer S := do
  let (d, s) ← s.openFile path makes
  s.write d new.toUTF8

-- A path goes on from what a link holds, read from the directory of the link.
#guard asks [] (text "a/g") "in d" && asks [] (text "a/up") "file" && asks [] (text "a/../f") "file"
#guard error [(text "b" · *> .done start)] == 2 && error [(text "c/x" · *> .done start)] == 40
#guard asks [] (·.find "b") .missing && asks [] (·.find "b" false) (.link "no")
-- Writing through a link makes what it leads to, unless that must be a directory.
#guard asks [writes "b" "new"] (text "no") "new"
#guard error [writes "s" "new"] == 21 && error [writes "c" "new"] == 40
-- Forty links are not too many.
private def chain (n : Nat) : S :=
  { start with links := (List.range n).map fun i => ([s!"l{i + 1}"], if i == 0 then "f" else s!"l{i}") }
#guard (chain 41).find "l40" == .done (.file 0) && (chain 41).find "l41" == .done .missing

-- A new name must be free, and no `/` may follow it.
#guard error [(·.makeLink "f" "b")] == 17 && error [(·.makeLink "f" "b/")] == 17 && error [(·.makeLink "f" "n/")] == 2
#guard error [(·.makeLink "" "n")] == 2 && error [(·.makeLink "f" "f/n")] == 20
#guard error [(·.addName "d" "n")] == 1 && error [(·.addName "no" "f")] == 2 && error [(·.addName "f" "a")] == 17

-- A file is there as long as it has a name, and its names are equal.
#guard asks [(·.addName "f" "d/h"), writes "d/h" "both", (·.removeFile "f")] (text "a/h") "both"
#guard asks [(·.addName "f" "h")] (·.status "h" true) ⟨0o100644, some 4, some 2⟩
#guard asks [(·.addName "f" "h"), (·.removeFile "f")] (·.status "h" true) ⟨0o100644, some 4, some 1⟩
#guard error [(·.addName "f" "h"), (·.removeFile "f"), (·.removeFile "f")] == 2

-- `removeFile` takes the link itself, and a link is no directory.
#guard asks [(·.removeFile "a")] (text "d/g") "in d"
#guard error [(·.removeDirectory "a")] == 20 && error [(·.removeDirectory "a/")] == 20 && error [(·.removeFile "a/")] == 20

-- What is known of a link, of what it leads to, and of a directory.
#guard asks [] (·.status "a" false) ⟨0o120777, some 1, some 1⟩ && asks [] (·.status "a" true) { mode := 0o40755 }
#guard asks [(·.makeDirectory "n" 0o7700)] (·.status "n" true) { mode := 0o41700 }
#guard asks [(·.makeDirectory "n" 0o700), (·.removeDirectory "n"), (·.makeDirectory "n")] (·.status "n" true) { mode := 0o40755 }

-- The working directory.
#guard asks [(·.changeDirectory "a")] (text "g") "in d" && asks [(·.changeDirectory "a")] (·.realPath "up") "/program/f"
#guard error [(·.changeDirectory "f")] == 20 && error [(·.changeDirectory "b")] == 2
#guard asks [] (·.realPath "/program/a/./up") "/program/f" && asks [] (·.realPath "//") "/"
#guard asks [(·.makeDirectory "/tmp/x"), (·.changeDirectory "/tmp/x")] (·.realPath ".") "/tmp/x"
#guard left [(·.changeDirectory "d"), (·.removeFile "g"), (·.removeFile "up"), (·.removeDirectory "../d")] matches .outside _
#guard start.realPath "/tmp/../x" matches .outside _

-- Making directories stops at a link that leads nowhere, and keeps what it made.
#guard asks [(·.makeDirectories "x/../b/y")] (·.find "x") .directory && asks [(·.makeDirectories "x/../b/y")] (·.find "no") .missing
#guard asks [(·.makeDirectories "a/x/y")] (·.find "d/x/y") .directory

-- A directory goes with its links, not with what they lead to.
#guard asks [(·.addName "f" "d/h"), (·.removeTree "d")] (text "f") "file" && asks [(·.removeTree "d")] (·.find "a") .missing
#guard error [(·.removeTree "a")] == 20 && error [(·.removeTree "no")] == 2

-- The names of temporary files after `seed(1)`.
#guard ({ key := 1 : SharedRandom }.name 8).1 == "uuvhtgtr" && (({ key := 1 : SharedRandom }.name 8).2.name 8).1 == "5raazjc3"

end MojoGrimoireTest.Core.Links
