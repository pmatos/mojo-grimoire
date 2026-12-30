/-!
Places in the file system (#1907): the names that lead there, and what a program finds outside
of its own directory.
-/

namespace MojoGrimoire.Core

/-- The names on the way from the directory where the program starts, or from
the root of the file system if the first of them is `temporaryRoot` or `rootName`. -/
abbrev FilePlace := List String

/-- The directory for temporary files, one of the two whose names a program finds beside
its own. It is one name here, which no file can have. -/
def temporaryRoot : String := "/tmp"

/-- The root of the file system, as the first name of a place. -/
def rootName : String := "/"

/-- The names in the root of the file system, which every Linux system may have
there. Nothing else is there. -/
def rootNames : List String :=
  ["bin", "boot", "dev", "etc", "home", "lib", "lib32", "lib64", "libx32", "lost+found", "media", "mnt", "nix", "opt",
   "proc", "root", "run", "sbin", "snap", "srv", "sys", "tmp", "usr", "var"]

/-- The way to the directory of the devices. -/
def devicePlace : FilePlace := [rootName, "dev"]

/-- Whether the names `p` lead to one of the directories that a program
finds, which nothing here is around. -/
def outermost (p : FilePlace) : Bool := p.isEmpty || p == [temporaryRoot] || p == [rootName]

/-- Whether the names `p` lead to what is in the root of the file system, where a program
can change nothing here. -/
def inRoot (p : FilePlace) : Bool := p.head? == some rootName

/-- What an open descriptor stands for: standard input, standard output (1) or the standard
error output (2), a file by its place in the list of files, a directory, `/dev/null`, or the
end of a pipe to read from or to write to, by its place in the list of pipes. -/
inductive OpenTarget where
  | input
  | output (number : Nat)
  | file (index : Nat)
  | directory (at_ : FilePlace)
  | null
  | pipe (index : Nat) (reads : Bool)
  deriving DecidableEq, Repr

/-- The devices that a program finds, by their names in `devicePlace`. -/
def devices : List (String × OpenTarget) := [("null", .null), ("stdin", .input)]

/-- The device that the names `p` lead to, if they lead to one. -/
def device? (p : FilePlace) : Option OpenTarget :=
  if p.dropLast == devicePlace then p.getLast?.bind (devices.lookup ·) else none

end MojoGrimoire.Core
