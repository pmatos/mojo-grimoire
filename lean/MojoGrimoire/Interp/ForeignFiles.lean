import MojoGrimoire.Core.SystemFiles
import MojoGrimoire.Interp.Environment
import MojoGrimoire.Interp.ForeignHeap
import MojoGrimoire.Interp.ForeignMemory
import MojoGrimoire.Interp.ForeignOutput
import MojoGrimoire.Interp.ForeignText

/-!
C functions on files, on the environment, and the random numbers of C (#2086).

A file that `fopen` opens has a record, whose address names it. The model
writes to the file at once, where C has a buffer. A program can only tell when
it reads the file in another way before it closes it.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-! # Files -/

/-- A change `act` of the surroundings that gives nothing: 0, or -1. -/
def settled (act : System → Answer System) : EvalM Int := do
  let r ← onSystem fun s => match act s with
    | .done s => .done ((), s)
    | .failed e => .failed e
    | .outside what => .outside what
  pure (match r with
    | .ok _ => 0
    | .error _ => -1)

/-- The path at `address`. -/
def pathAt (address : Int) : EvalM String := do programText (← textAt address.toNat) "a path"

/-- `fopen(path, mode)`: the address of the record of the file, or 0. -/
def openStream (path mode : Int) : EvalM Nat := do
  let some mode := openModeOf (← programText (← textAt mode.toNat) "a mode") | do
    noteError argumentError
    return 0
  match ← onSystem (·.openFile · mode) (← pathAt path) with
  | .error _ => pure 0
  | .ok d =>
    let address ← newBlock 552
    changeForeign fun s => { s with streams := ⟨address, d, false, false⟩ :: s.streams }
    pure address
where
  onSystem (act : System → String → Answer (Nat × System)) (path : String) : EvalM (Except FileError Nat) :=
    Interp.onSystem (act · path)

/-- The open file whose record is at `address`. -/
def streamAt (address : Int) : EvalM OpenStream := do
  let some f := (← foreignState).streams.find? (·.address == address.toNat)
    | throw (.outside "a file of C that is none, or is closed")
  pure f

/-- Changes what the C library keeps of the file `f`. -/
def changeStream (f : OpenStream) (change : OpenStream → OpenStream) : EvalM Unit :=
  changeForeign fun s => { s with streams := s.streams.map fun g => if g.address == f.address then change g else g }

/-- Reads from the file `f` as many bytes as `size` says, given what the file
holds and the position, and notes whether that was the end. -/
def readStream (f : OpenStream) (act : System → Answer (ByteArray × System)) (whole : ByteArray → Bool) :
    EvalM ByteArray := do
  match ← onSystem act with
  | .error _ => do changeStream f ({ · with failed := true }); pure .empty
  | .ok bytes => do
    unless whole bytes do changeStream f ({ · with atEnd := true })
    pure bytes

/-- `fgets(to, n, f)`: the rest of the line, at most `n - 1` bytes. -/
def readLineTo (to : Int) (n : Int) (f : OpenStream) : EvalM Int := do
  if n < 2 then throw (.outside "`fgets` with room for no byte")
  let most := (n - 1).toNat
  let lineSize (bytes : ByteArray) (i : Nat) : Option Nat := match bytes.findIdx? (· == 10) i with
    | some j => some (min most (j + 1 - i))
    | none => some most
  let bytes ← readStream f (·.readWith f.descriptor lineSize) fun bytes =>
    bytes.size == most || (bytes.size != 0 && bytes.get! (bytes.size - 1) == 10)
  if bytes.size == 0 then return 0
  putText to.toNat bytes.toList
  pure to

/-- `fseek(f, n, how)`. -/
def seekStream (f : OpenStream) (n how : Int) : EvalM Int := do
  let whence? : Option Whence := match how with
    | 0 => some .start
    | 1 => some .here
    | 2 => some .fromEnd
    | _ => none
  let some whence := whence? | do
    noteError argumentError
    return -1
  match ← onSystem (·.seek f.descriptor n whence) with
  | .error _ => pure (-1)
  | .ok _ => do changeStream f ({ · with atEnd := false }); pure 0

/-- What the functions on files take: an address is a `UInt64`. -/
def fileFunctions : List (Name × List IntKind) :=
  let one := [IntKind.uint64]
  let two := [IntKind.uint64, .uint64]
  let block := [IntKind.uint64, .uint64, .uint64, .uint64]
  [("fopen", two), ("fclose", one), ("fgets", [.uint64, .int32, .uint64]), ("fgetc", one), ("getc", one),
   ("fread", block), ("fwrite", block), ("fputs", two), ("fputc", [.int32, .uint64]), ("putc", [.int32, .uint64]),
   ("ftell", one), ("fseek", [.uint64, .int64, .int32]), ("rewind", one), ("feof", one), ("ferror", one),
   ("fflush", one), ("fileno", one), ("puts", one), ("putchar", [.int32]), ("write", [.int32, .uint64, .int64]), ("pipe", one),
   ("unlink", one), ("remove", one), ("rmdir", one), ("mkdir", [.uint64, .int32]), ("access", [.uint64, .int32])]

/-- Writes `bytes` to the file `f`, and gives whether it could. -/
def writeStream (f : OpenStream) (bytes : List UInt8) : EvalM Bool := do
  let r ← settle (← writeOutput f.descriptor ⟨bytes.toArray⟩)
  if r < 0 then changeStream f ({ · with failed := true })
  pure (r ≥ 0)

/-- Runs the function `g` of `fileFunctions` on `args`. -/
def runOnFiles (g : Name) (args : List Int) : EvalM ForeignResult := do
  let a := args.getD 0 0
  let b := args.getD 1 0
  let c := args.getD 2 0
  let half (n : Int) : ForeignResult := given .int32 n
  match g with
  | "fopen" => return given .uint64 (← openStream a b)
  | "fclose" =>
    let f ← streamAt a
    let r ← settled (·.closeFile f.descriptor)
    changeForeign fun s => { s with streams := s.streams.filter (·.address != f.address) }
    freeBlock f.address
    return half r
  | "fgets" => return given .uint64 (← readLineTo a b (← streamAt c))
  | "fgetc" | "getc" =>
    let f ← streamAt a
    let bytes ← readStream f (·.read f.descriptor 1) (·.size == 1)
    return half (if bytes.size == 0 then -1 else (bytes.get! 0).toNat)
  | "fread" =>
    let f ← streamAt (args.getD 3 0)
    if b * c == 0 then return given .uint64 0
    let bytes ← readStream f (·.read f.descriptor (b * c).toNat) (·.size == (b * c).toNat)
    writeMemory a.toNat bytes
    return given .uint64 (bytes.size / b)
  | "fwrite" =>
    let f ← streamAt (args.getD 3 0)
    if b * c == 0 then return given .uint64 0
    let done ← writeStream f (← bytesOf a.toNat (b * c))
    return given .uint64 (if done then c else 0)
  | "fputs" => return half (if ← writeStream (← streamAt b) (← textAt a.toNat) then 1 else -1)
  | "fputc" | "putc" =>
    let byte := (a % 256).toNat
    return half (if ← writeStream (← streamAt b) [UInt8.ofNat byte] then byte else -1)
  | "ftell" =>
    let f ← streamAt a
    match ← onSystem (·.seek f.descriptor 0 .here) with
    | .ok n => return given .int64 n
    | .error _ => return given .int64 (-1)
  | "fseek" => return half (← seekStream (← streamAt a) b c)
  | "rewind" =>
    let f ← streamAt a
    discard (seekStream f 0 0)
    changeStream f ({ · with failed := false })
    return []
  | "feof" => return half (if (← streamAt a).atEnd then 1 else 0)
  | "ferror" => return half (if (← streamAt a).failed then 1 else 0)
  | "fflush" => do
    if a == 0 then return half (if ← flushOutput then 0 else -1)
    discard (streamAt a)
    return half 0
  | "fileno" => return half (← streamAt a).descriptor
  | "puts" =>
    let text ← textAt a.toNat
    bufferOutput (text ++ [10])
    return half (text.length + 1)
  | "putchar" => do
    let byte := (a % 256).toNat
    bufferOutput [UInt8.ofNat byte]
    return half byte
  | "write" => return given .int64 (← settle (← writeDescriptor a b.toNat c))
  | "pipe" => return given .int32 (← settle (← makePipe a.toNat))
  | "unlink" => let p ← pathAt a; return half (← settled (·.removeFile p))
  | "rmdir" => let p ← pathAt a; return half (← settled (·.removeDirectory p))
  | "remove" =>
    let p ← pathAt a
    let isDirectory ← onSystem fun s => match s.find p with
      | .done e => .done (e == .directory, s)
      | .failed e => .failed e
      | .outside what => .outside what
    return half (← settled fun s => if isDirectory matches .ok true then s.removeDirectory p else s.removeFile p)
  | "mkdir" => let p ← pathAt a; return half (← settled (·.makeDirectory p))
  | _ => do
    if b < 0 || b > 7 then throw (.outside "a call of `access` of this form")
    if b % 2 == 1 then throw (.outside "whether a file may be run")
    let p ← pathAt a
    match ← onSystem (·.isThere p) with
    | .ok () => return half 0
    | .error _ => return half (-1)

/-! # The environment, random numbers and the rest -/

/-- A new block with the text `text`. -/
def newText (text : List UInt8) : EvalM Nat := do
  let address ← newBlock (text.length + 1)
  putText address text
  pure address

/-- What the other functions of this file take. -/
def libraryFunctions : List (Name × List IntKind) :=
  [("strdup", [.uint64]), ("strndup", [.uint64, .uint64]), ("strerror", [.int32]), ("getenv", [.uint64]),
   ("setenv", [.uint64, .uint64, .int32]), ("unsetenv", [.uint64]), ("putenv", [.uint64]), ("srand", [.uint32]), ("srandom", [.uint32]),
   ("rand", []), ("random", []), ("time", [.uint64]), ("gettimeofday", [.uint64, .uint64]), ("sleep", [.uint32]),
   ("isatty", [.int32]), ("nan", [.uint64]), ("nanf", [.uint64]), ("exit", [.int32]), ("_exit", [.int32]), ("_Exit", [.int32]), ("getpid", []), ("getppid", []), ("getuid", []), ("geteuid", []), ("getgid", []),
   ("getegid", []), ("getpagesize", []), ("sysconf", [.int32]), ("gethostname", [.uint64, .uint64]),
   ("getentropy", [.uint64, .uint64]), ("pthread_self", []), ("pthread_mutex_init", [.uint64, .uint64]),
   ("pthread_mutex_lock", [.uint64]), ("pthread_mutex_trylock", [.uint64]), ("pthread_mutex_unlock", [.uint64]),
   ("pthread_mutex_destroy", [.uint64]), ("sched_yield", []),
   ("$errno", []), ("$setErrno", [.int32])]

/-- Runs the function `g` of `libraryFunctions` on `args`. -/
def runInLibrary (g : Name) (args : List Int) : EvalM ForeignResult := do
  let a := args.getD 0 0
  let b := args.getD 1 0
  let changed (act : System → Option System) : EvalM ForeignResult := do
    return given .int32 (← settled fun s => match act s with
      | some s => .done s
      | none => .failed .invalidArgument)
  let isSet (x : String) : EvalM Bool := do return ((← get).system.bind (·.variable? x)).isSome
  if ["getenv", "setenv", "unsetenv", "putenv"].contains g then readVariables
  let name : EvalM String := do programText (← textAt a.toNat) "a name"
  if g.startsWith "pthread_" && (← get).threads.others > 0 then throw (.outside s!"`{g}` with several threads")
  match g with
  | "strdup" => return given .uint64 (← newText (← textAt a.toNat))
  | "strndup" => return given .uint64 (← newText (← textUpTo a.toNat b))
  | "strerror" => return given .uint64 (← newText (asciiBytes (errorMessage a)))
  | "getenv" =>
    let x ← name
    let some s := (← get).system | throw (.outside "what surrounds a run, at compile time")
    let some v := s.variable? x | return given .uint64 0
    if ((← foreignState).variables.lookup x).isNone then
      keepVariable x (← newText s!"{x}={v}".toUTF8.toList)
    let some address := (← foreignState).variables.lookup x | return given .uint64 0
    return given .uint64 (address + x.utf8ByteSize + 1)
  | "setenv" =>
    let x ← name
    let v ← programText (← textAt b.toNat) "a value"
    if args.getD 2 0 != 0 || !(← isSet x) then releaseVariable x
    changed (·.setVariable x v (args.getD 2 0 != 0))
  | "putenv" =>
    let text ← name
    match variableOf text with
    | none => do releaseVariable text; changed (·.unsetVariable text)
    | some (x, v) => do keepVariable x a.toNat; changed (·.setVariable x v true)
  | "unsetenv" => do let x ← name; releaseVariable x; changed (·.unsetVariable x)
  | "srand" | "srandom" => do changeForeign fun s => { s with random := randomFrom a.toNat }; return []
  | "rand" | "random" =>
    let (n, ns) := nextRandom (← foreignState).random
    changeForeign fun s => { s with random := ns }
    return given (if g == "rand" then .int32 else .int64) n
  | "time" =>
    let .ok now ← onSystem (.done ·.readClock) | return given .int64 (-1)
    let seconds := startDate + now / 1000000000
    if a != 0 then writeWords a.toNat [seconds]
    return given .int64 seconds
  | "gettimeofday" =>
    let .ok now ← onSystem (.done ·.readClock) | return given .int32 (-1)
    if b != 0 then throw (.outside "the time zone of `gettimeofday`")
    writeWords a.toNat [startDate + now / 1000000000, now % 1000000000 / 1000]
    return given .int32 0
  | "sleep" => do
    waitFor (a.toNat * 1000000000)
    return given .uint32 0
  | "isatty" => return given .int32 0
  | "nan" | "nanf" =>
    if !(← textAt a.toNat).isEmpty then throw (.outside "a NaN with bits of its own")
    return [.float (.round (if g == "nan" then .float64 else .float32) .nan)]
  | "exit" => fail (.exited a)
  | "_exit" | "_Exit" => do
    -- The program ends at once: nothing is called or written any more.
    changeForeign fun s => { s with atEnd := [], output := .empty }
    fail (.exited a)
  | "getpid" => return given .int32 processNumber
  | "getppid" => return given .int32 1
  | "getuid" | "geteuid" | "getgid" | "getegid" => return given .int32 processNumber
  | "getpagesize" => return given .int32 pageSize
  | "sched_yield" => do turn; return given .int32 0
  | "pthread_self" => return given .uint64 processNumber
  | "sysconf" => match a with
    | 30 => return given .int64 pageSize
    -- The processors that are there, and those at work.
    | 83 | 84 => return given .int64 1
    | _ => throw (.outside s!"the question {a} of `sysconf`")
  | "gethostname" =>
    let host := asciiBytes "localhost"
    if b ≤ host.length then throw (.outside "too little memory for `gethostname`")
    putText a.toNat host
    return given .int32 0
  | "getentropy" =>
    if b > 256 then
      noteError 5
      return given .int32 (-1)
    -- Any bytes will do, and these are those of `random`.
    let start : List UInt8 × List Nat := ([], (← foreignState).random)
    let (made, ns) := (List.range b.toNat).foldl (init := start) fun (made, ns) _ =>
      let (n, ns) := nextRandom ns
      (UInt8.ofNat (n / 256) :: made, ns)
    changeForeign fun s => { s with random := ns }
    writeMemory a.toNat ⟨made.toArray⟩
    return given .int32 0
  -- The first word of a lock is 1 while it is taken.
  | "pthread_mutex_init" | "pthread_mutex_unlock" | "pthread_mutex_destroy" => do
    writeWords a.toNat [0]
    return given .int32 0
  | "pthread_mutex_lock" | "pthread_mutex_trylock" =>
    if (← readWord a.toNat) != 0 then
      if g == "pthread_mutex_lock" then throw (.outside "a lock that is taken already, which waits for ever")
      return given .int32 16
    writeWords a.toNat [1]
    return given .int32 0
  | "$errno" => return given .int32 (← foreignState).error
  | _ => do noteError a; return []

end MojoGrimoire.Interp
