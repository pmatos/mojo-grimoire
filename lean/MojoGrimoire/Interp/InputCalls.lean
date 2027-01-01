import MojoGrimoire.Core.Links
import MojoGrimoire.Core.PathText
import MojoGrimoire.Check.InputCalls
import MojoGrimoire.Interp.OutputText
import MojoGrimoire.Interp.String

/-!
What the calls on what surrounds a run do (#1821,
`MojoGrimoire.Check.inputSig`), by the operations on files
(`MojoGrimoire.Core.System`), and the errors that they raise.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- What the operation `act` gives, whose error is raised with the name `what`
of the operation. -/
def onFile {α : Type} (what : String) (act : System → Answer (α × System)) : EvalM α := do
  match ← onSystem act with
  | .ok a => pure a
  | .error e => throw (raiseText (e.text what))

/-- The operation `act` that only looks at what surrounds the run, as one that
leaves it as it is. -/
def looking {α : Type} (act : System → Answer α) (s : System) : Answer (α × System) :=
  match act s with
  | .done a => .done (a, s)
  | .failed e => .failed e
  | .outside what => .outside what

/-- What the path `path` leads to, or its last name when `last` does not
hold. -/
def lookAt (path : String) (last : Bool := true) : EvalM Entry :=
  onFile "" (looking (·.find path last))

/-- Makes the directory `path` with the rights `mode`, and those on the way to
it with the usual ones. One that is there already is an error unless `existing`
holds. -/
def makeAll (path : String) (mode : Nat) (existing : Bool) : EvalM Unit := do
  let head := pathHead (withoutSlashes path)
  let missing := !head.isEmpty && (← lookAt head) == .missing
  -- What stops this shows again in the last step.
  if missing then let _ ← onSystem (changing (·.makeDirectories head))
  if missing && pathName (withoutSlashes path) == "." then return
  match ← onSystem (changing (·.makeDirectory path mode)) with
  | .ok () => pure ()
  | .error e => unless existing && (← lookAt path) == .directory do throw (raiseText (e.text s!"mkdir {path}"))

/-- Makes the directories on the way to the file `path`. -/
def makeParents (path : String) : EvalM Unit := do
  let some parent := parentPath? path | return
  if parent.isEmpty then return
  match ← lookAt parent with
  | .directory => pure ()
  | .file _ | .link _ | .device _ => throw (raiseText (fileInTheWay parent))
  | .missing => makeAll parent usualRights true

/-- Opens the file `path` in the mode written `mode`, and gives its
descriptor. -/
def openFile (path mode : String) : EvalM Nat := do
  let some access := openMode? mode | throw (raiseText (noMode path))
  if access.creates then makeParents path
  onFile s!"open {path}" (·.openFile path access)

/-- Removes the directories that `path` lies in, the inner ones first, until one
is not empty. There are no more than `fuel`. -/
def removeParents (path : String) : Nat → EvalM Unit
  | 0 => pure ()
  | fuel + 1 => do
    let head := pathHead (withoutSlashes path)
    if head.isEmpty then return
    match ← onSystem (changing (·.removeDirectory head)) with
    | .ok () => removeParents head fuel
    | .error _ => pure ()

/-- Writes `bytes` to the open file `d` at once, where `stops` says what a file that is
not open for writing does. -/
def writeBytes (d : Nat) (bytes : ByteArray) (stops : FileError → Signal) : EvalM Unit := do
  if let .error e ← sendBytes d bytes then throw (stops e)

/-- How a program ends that writes to a file that is not open for writing, where no
error is raised. -/
def failedWrite (_ : FileError) : Signal := .outside s!"{crashReport}a write that failed"

/-- The bytes that the list `v` of numbers holds. -/
def Value.byteArray (v : Value) : ByteArray :=
  match v with
  | .list xs _ => ⟨(xs.toList.map fun x => (x.bits?.getD 0).toUInt8).toArray⟩
  | _ => .empty

/-- Reads at most `size` bytes of the file `d`, or all that are left when
`size` is negative. -/
def readBytes (d : Nat) (size : Int) (what : String) : EvalM ByteArray :=
  onFile what fun s =>
    if size < 0 then s.readWith d fun _ _ => none else s.read d size.toNat

/-- Moves the position of the file `d` to `offset`, counted from what the
number `whence` says. Some systems give a meaning to 3 and 4. -/
def seekFrom (d : Nat) (offset whence : Int) (s : System) : Answer (Nat × System) :=
  match whence with
  | 0 => s.seek d offset .start
  | 1 => s.seek d offset .here
  | 2 => s.seek d offset .fromEnd
  | 3 | 4 => .outside "a move to data or to a hole of a file"
  | _ => .failed .invalidArgument

/-- Reads a line of what has the number 0, standard input at first, without its line feed. -/
def inputLine : EvalM String := do
  let bytes ← match ← onSystem (·.readLine 0) with
    | .ok bytes => pure bytes
    | .error .isADirectory => pure .empty
    | .error _ => throw (raiseText "stream is not open")
  if bytes.isEmpty then throw (raiseText "EOF")
  let bytes := if bytes.data.back? == some 10 then bytes.extract 0 (bytes.size - 1) else bytes
  match textOf bytes with
  | .ok line => pure line
  | .error _ => throw (.outside "a line of input that is not UTF-8")

/-- The path from the root to what `path` leads to. -/
def realPath (path : String) : EvalM String := do
  match ← onSystem (looking (·.realPath path)) with
  | .ok real => pure real
  | .error e => throw (raiseText s!"realpath failed to resolve: {e.reason}")

/-- The integer that a value is, if it is one. -/
def Value.whole? (v : Value) : Option Int := do
  let .int x ← v.number? | failure
  pure x.toInt

/-- The value of the call `f` on what surrounds the run, of the arguments
`args`. -/
def inputResult (f : Name) (args : List Value) : EvalM Value := do
  let wholes := args.filterMap (·.whole?)
  match f, args, wholes with
  | "$fileOpen", [.string path, .string mode], _ => do pure (.int (← openFile path mode))
  | "$fileRead", [_, _, .string what], [d, size] => do
    match textOf (← readBytes (numberOf d) size what) with
    | .ok text => pure (.string text)
    | .error i => throw (raiseText s!"{what}: invalid UTF-8 at byte index {i}")
  | "$fileReadBytes", [_, _, .string what], [d, size] => do
    let bytes := (← readBytes (numberOf d) size what).toList.map fun b => Value.num (.ofInt (.int .uint8) b.toNat)
    pure (.list (.ofList bytes) bytes.length)
  | "$fileSeek", _, [d, offset, whence] => do
    let n ← onFile "lseek" (seekFrom (numberOf d) offset whence)
    pure (.num (.ofInt (.int .uint64) n))
  | "$fileWrite", [_, .string text], [d] | "$descriptorText", [_, .string text], [d] => do
    writeText (numberOf d) text
    pure .none
  | "$fileWriteString", [_, .string text], [d] => do
    writeBytes (numberOf d) text.toUTF8 failedWrite
    pure .none
  | "$fileWriteBytes", [_, bytes], [d] => do
    writeBytes (numberOf d) bytes.byteArray failedWrite
    pure .none
  | "$fileWriteAll", [_, bytes], [d] => do
    writeBytes (numberOf d) bytes.byteArray fun e => raiseText (e.text "write")
    pure .none
  | "$fileClose", _, [d] => do
    let _ ← onSystem (changing (·.closeFile (numberOf d)))
    pure .none
  | "$fileSend", [_, bytes], [d] => do
    if (← get).system.isSome || d == 1 || d == 2 then discard (sendBytes (numberOf d) bytes.byteArray)
    pure .none
  | "$descriptorClose", _, [d] => do
    onFile "close" (changing (·.closeFile (numberOf d)))
    pure .none
  | "$descriptorEnter", _, [d] => do
    onFile "fchdir" (changing (·.enterDirectory (numberOf d)))
    pure .none
  | "$descriptorCopy", _, [d] => do pure (.int (← onFile "fcntl" (·.duplicate (numberOf d) 3 true)))
  | "$descriptorRefused", _, _ => do
    -- At compile time there are no surroundings, and this fails.
    onFile "" (looking fun _ => .done ())
    throw (.outside s!"{crashReport}a file with a number below 0")
  | "$fileIsTerminal", _, _ | "$numberIsTerminal", _, _ => .bool <$> onFile "" (looking fun _ => .done false)
  | "$pipeMake", [.bool first, .bool second], _ => do
    let (one, other) ← onFile "pipe" fun s => .done (s.makePipe first second)
    pure (.list (.ofList [.int one, .int other]) 2)
  | "$fileRemove", [.string path], _ => do
    onFile s!"unlink {path}" (changing (·.removeFile path))
    pure .none
  | "$directoryMake", [.string path, _], [mode] => do
    onFile s!"mkdir {path}" (changing (·.makeDirectory path mode.toNat))
    pure .none
  | "$directoriesMake", [.string path, _, .bool existing], [mode] => do
    makeAll path mode.toNat existing
    pure .none
  | "$directoryRemove", [.string path], _ => do
    onFile s!"rmdir {path}" (changing (·.removeDirectory path))
    pure .none
  | "$parentsRemove", [.string path], _ => do
    removeParents path path.length
    pure .none
  | "$directoryNames", [.string path], _ => do
    let names ← onFile s!"opendir {path}" (looking (·.listDirectory path))
    pure (.list (.ofList (names.map .string)) names.length)
  | "$fileSize", [.string path], _ => do pure (.int (← onFile s!"stat {path}" (looking (·.fileSize path))))
  | "$pathIsThere", [.string path], _ => do pure (.bool ((← lookAt path) != .missing))
  | "$pathIsFile", [.string path], _ => do pure (.bool ((← lookAt path) matches .file _))
  | "$pathIsDirectory", [.string path], _ => do pure (.bool ((← lookAt path) matches .directory))
  | "$pathIsLink", [.string path], _ => do pure (.bool ((← lookAt path false) matches .link _))
  | "$pathReal", [.string path], _ => .string <$> realPath path
  | "$fileStatus", [.string what, .string path, .bool last], _ => do
    let found ← onFile s!"{what} {path}" (looking (·.status path last))
    let number (n : Option Nat) : Value := .int (n.elim (-1) Int.ofNat)
    pure (.list (.ofList [.int found.mode, number found.size, number found.names]) 3)
  | "$linkMake", [.string target, .string path], _ => do
    onFile s!"symlink {path}" (changing (·.makeLink target path))
    pure .none
  | "$nameAdd", [.string path, .string other], _ => do
    onFile s!"link {other}" (changing (·.addName path other))
    pure .none
  | "$directoryChange", [.string path], _ => do
    onFile s!"chdir {path}" (changing (·.changeDirectory path))
    pure .none
  | "$treeRemove", [.string path], _ => do
    onFile s!"opendir {path}" (changing (·.removeTree path))
    pure .none
  | "$temporaryName", [], _ =>
    .string <$> onFile "" fun s => let (name, random) := s.random.name 8; .done (name, { s with random })
  | "$errorCode", [.string text], _ => pure (.int (errorCode text))
  | "$errorShown", [.string text, .string kind], _ => pure (.string (errorShown text kind))
  | "$pathName", [.string path], _ => pure (.string (pathName path))
  | "$pathHead", [.string path], _ => pure (.string (pathHead path))
  | "$pathJoin", [.string path, .string other], _ => pure (.string (joinPaths path other))
  | "$pathSuffix", [.string path], _ => pure (.string (pathSuffix path))
  | "$pathRepr", [.string path], _ => pure (.string s!"Path({textRepr path})")
  | "$pathNormal", [.string path], _ => pure (.string (normalPath path))
  | "$pathRoot", [.string path], _ => pure (.string (pathRoot path))
  | "$pathRest", [.string path], _ => pure (.string (pathRest path))
  | "$pathStem", [.string path], _ => pure (.string (pathStem path))
  | "$pathExtension", [.string path], _ => pure (.string (pathExtension path))
  | "$pathVariables", [.string path], _ => .string <$> onFile "" (looking (·.expandVariables path))
  | "$pathUser", [.string path], _ => .string <$> onFile "" (looking (·.expandHome path))
  | "$inputLine", [.string prompt], _ => do
    writeText 1 prompt
    .string <$> inputLine
  | "$workingDirectory", [], _ => .string <$> onFile "" fun s => .done (s.absolute s.current, s)
  | "$outside", [.string what], _ => throw (.outside what)
  | "$randomSeed", _, [key] => do
    let _ ← onSystem fun s => .done ((), { s with random := { key := UInt64.ofInt key } })
    pure .none
  | "$randomWord", [], _ => do
    let n ← onFile "" fun s => let (n, random) := s.random.next; .done (n, { s with random })
    pure (.num (.ofInt (.int .uint64) n.toNat))
  | "$philoxWord", _, [key, low, high, rounds, i] =>
    let block := philox rounds.toNat (UInt64.ofInt key) ((high.toNat <<< 64) + low.toNat)
    pure (.num (.ofInt (.int .uint32) (block.word i.toNat).toNat))
  | "$arguments", [], _ => do
    let names ← onFile "" fun s => .done (s.arguments, s)
    pure (.list (.ofList (names.map .string)) names.length)
  | _, _, _ => throw (.error (.stuck "a call on what surrounds the run with other arguments"))

end MojoGrimoire.Interp
