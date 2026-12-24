import MojoGrimoire.Core.System

/-!
Removing files, and making, removing and listing directories (#1821), as
Linux does.
-/

namespace MojoGrimoire.Core

/-- The path `path` without the `/` at its end. -/
def withoutSlashes (path : String) : String := (path.dropEndWhile (· == '/')).toString

/-- Removes the file that `path` names. Its open files keep what it holds. -/
def System.removeFile (s : System) (path : String) : Answer System :=
  match s.resolve path with
  | .failed e => .failed e
  | .outside what => .outside what
  | .done p => match s.entry p with
    | .missing => .failed .noSuchFile
    | .directory => .failed .isADirectory
    | .file i => .done { s with files := s.files.modify i fun (_, bytes) => ([], bytes) }

/-- Makes the directory `path` in one that is there. -/
def System.makeDirectory (s : System) (path : String) : Answer System :=
  match s.resolve (if path.startsWith "/" then path else withoutSlashes path) with
  | .failed e => .failed e
  | .outside what => .outside what
  | .done p => match s.entry p with
    | .missing => .done { s with directories := p :: s.directories }
    | _ => .failed .alreadyThere

/-- The names in the directory at `p`, those of files first. -/
def System.namesIn (s : System) (p : FilePlace) : List String :=
  (s.files.toList.map (·.1) ++ s.directories).filterMap fun q =>
    if q.dropLast == p then q.getLast? else none

/-- Removes the directory `path`, which must be empty. A last name `.` is none
that can be removed. -/
def System.removeDirectory (s : System) (path : String) : Answer System :=
  match s.resolve path with
  | .failed e => .failed e
  | .outside what => .outside what
  | .done p => match s.entry p with
    | .missing => .failed .noSuchFile
    | .file _ => .failed .notADirectory
    | .directory =>
      let last := ((withoutSlashes path).splitOn "/").getLast?
      if last == some "." then .failed .invalidArgument
      else if last == some ".." || !(s.namesIn p).isEmpty then .failed .notEmpty
      else .done { s with directories := s.directories.filter (· != p) }

/-- The names in the directory `path`. The order of two or more is that of the
disk, which nothing here says. -/
def System.listDirectory (s : System) (path : String) : Answer (List String) :=
  match s.resolve path with
  | .failed e => .failed e
  | .outside what => .outside what
  | .done p => match s.entry p with
    | .missing => .failed .noSuchFile
    | .file _ => .failed .notADirectory
    | .directory => match s.namesIn p with
      | [] => .done []
      | [x] => .done [x]
      | _ => .outside "the order of the names in a directory"

/-- The number of bytes in the file `path`. -/
def System.fileSize (s : System) (path : String) : Answer Nat :=
  match s.resolve path with
  | .failed e => .failed e
  | .outside what => .outside what
  | .done p => match s.entry p with
    | .missing => .failed .noSuchFile
    | .directory => .outside "the size of a directory"
    | .file i => .done (s.contents (.file i)).size

end MojoGrimoire.Core
