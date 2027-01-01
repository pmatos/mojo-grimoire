import MojoGrimoire.Core.OpenFiles
import MojoGrimoire.Core.TextRepr

/-!
The texts of the library's functions on files (#1821): the modes that open a
file, the errors, the check that bytes are UTF-8, and the parts of a path.
-/

namespace MojoGrimoire.Core

/-- What the mode written `m` opens a file for, if it is a mode. -/
def openMode? : String → Option OpenMode
  | "r" => some { reads := true, closesOnExec := true }
  | "w" => some { writes := true, creates := true, truncates := true, closesOnExec := true }
  | "rw" => some { reads := true, writes := true, creates := true, closesOnExec := true }
  | "a" => some { writes := true, appends := true, creates := true, closesOnExec := true }
  | _ => none

/-- Why an operation failed, in words. -/
def FileError.reason : FileError → String
  | .notPermitted => "Operation not permitted"
  | .noSuchFile => "No such file or directory"
  | .badDescriptor => "Bad file descriptor"
  | .notADirectory => "Not a directory"
  | .isADirectory => "Is a directory"
  | .invalidArgument => "Invalid argument"
  | .alreadyThere => "File exists"
  | .notEmpty => "Directory not empty"
  | .tooManyLinks => "Too many levels of symbolic links"
  | .cannotSeek => "Illegal seek"
  | .noAccess => "Permission denied"
  | .brokenPipe => "Broken pipe"

/-- The text of the error `e` of the operation `what`, which names its path if
it has one. -/
def FileError.text (what : String) (e : FileError) : String := s!"{what}: {e.reason} (os error {e.number})"

/-- The text of the error of a directory `path` that would be made where a
file stands. -/
def fileInTheWay (path : String) : String := FileError.alreadyThere.text s!"mkdir {path}"

/-- The text of the error of opening `path` in a mode that is none. -/
def noMode (path : String) : String := s!"open {path}: invalid mode, expected one of \"r\", \"w\", \"rw\" or \"a\""

/-- The number that stands for the kind of an error on a file with the text `text`: that
of the system, or for one of the library's own the number of the system's error that
says the same, 22 for a mode that is none and 84 for bytes that are no text. -/
def errorCode (text : String) : Int :=
  let message := ((text.splitOn ": ").getLast?).getD ""
  match message.splitOn " (os error " with
  | [_, n] => (n.dropEnd 1).toInt?.getD 0
  | _ => if message.startsWith "invalid mode" then 22 else 84

/-- How `repr` shows an error on a file with the text `text`, which is
`OPERATION PATH: MESSAGE (os error N)`, with no path when the operation has none and
no number when the error is the library's own. `kind` is its kind. -/
def errorShown (text kind : String) : String :=
  let parts := text.splitOn ": "
  let what := ": ".intercalate parts.dropLast
  let words := what.splitOn " "
  let path := if words.length < 2 then [] else [s!"path={textRepr (" ".intercalate (words.drop 1))}"]
  let (message, number) := match (parts.getLast?.getD "").splitOn " (os error " with
    | [m, n] => (m, [s!"errno={n.dropEnd 1}"])
    | m => (" (os error ".intercalate m, [])
  let shown := [s!"operation={textRepr (words.headD "")}"] ++ path ++ number ++ [s!"kind={kind}", s!"message={textRepr message}"]
  s!"IOError({", ".intercalate shown})"

/-- The directory that a file at `path` lies in, as the path writes it, unless
the path is one name. -/
def parentPath? (path : String) : Option String :=
  match (path.splitOn "/").dropLast with
  | [] => none
  | names => some ("/".intercalate (names.reverse.dropWhile (·.isEmpty)).reverse)

/-- The first index from `i` on where the bytes `b` are not UTF-8, looking at
no more than `fuel` characters. -/
def invalidFrom (b : ByteArray) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    match b.utf8DecodeChar? i with
    | some c => invalidFrom b (i + c.utf8Size) fuel
    | none => i

/-- The text that the bytes `b` are in UTF-8, or the index of the first that
starts no character. -/
def textOf (b : ByteArray) : Except Nat String :=
  match String.fromUTF8? b with
  | some s => .ok s
  | none => .error (invalidFrom b 0 b.size)

/-- The last name of the path `path`, empty after a last `/`. -/
def pathName (path : String) : String := (path.splitOn "/").getLast?.getD ""

/-- What stands before the last name of the path `path`, without the `/` at its
end, unless it has nothing else. -/
def pathHead (path : String) : String :=
  let head := "/".intercalate ((path.splitOn "/").dropLast ++ [""])
  let short := (head.dropEndWhile (· == '/')).toString
  if short.isEmpty then head else short

/-- The path `other` seen from the path `path`: `other` alone if it starts at
the root. -/
def joinPaths (path other : String) : String :=
  if other.startsWith "/" then other
  else if path.isEmpty || path.endsWith "/" then path ++ other
  else path ++ "/" ++ other

/-- What follows the last dot of the path's last name, and the dot: nothing if
that dot starts or ends the name. -/
def pathSuffix (path : String) : String :=
  match (pathName path).splitOn "." |>.reverse with
  | last :: first :: rest => if last.isEmpty || (rest.isEmpty && first.isEmpty) then "" else "." ++ last
  | _ => ""

end MojoGrimoire.Core
