import MojoGrimoire.Core.FloatOps
import MojoGrimoire.Core.ForeignState
import MojoGrimoire.Core.ThreadOrder

/-!
What a program finds around it when it runs: its arguments, the variables of
its environment, its standard input, the files below the directory where it
runs, and a clock (#1907, #1821, #1906).

The language leaves all of these to the machine, so they are an input of the
run, and nothing by default: no arguments but the program's own name, no
variables, no input and an empty directory. A run is then a function of the
program and of what surrounds it. The clock moves only when the program reads
it, by a fixed step, or sleeps, so that two runs print the same and a loop that
waits for a time to pass ends.

The operations are those that the system offers to every program, and the
library's own functions are made of them. A path leads from the directory
where the program runs. One that leads out of it is outside the subset, since
nothing here says what is there.
-/

namespace MojoGrimoire.Core

/-- The ways an operation on a file fails. -/
inductive FileError where
  | noSuchFile
  | badDescriptor
  | notADirectory
  | isADirectory
  | invalidArgument
  | alreadyThere
  | notEmpty
  deriving DecidableEq, Repr

/-- The number that the system gives the error, which C calls `errno`. -/
def FileError.number : FileError → Nat
  | .noSuchFile => 2
  | .badDescriptor => 9
  | .notADirectory => 20
  | .isADirectory => 21
  | .invalidArgument => 22
  | .alreadyThere => 17
  | .notEmpty => 39

/-- What an operation gives: a result, an error, or nothing where the answer
depends on what the model does not know. -/
inductive Answer (α : Type) where
  | done (a : α)
  | failed (e : FileError)
  | outside (what : String)
  deriving DecidableEq, Repr

/-- The names on the way from the directory where the program runs. -/
abbrev FilePlace := List String

/-- What an open descriptor stands for: standard input, or a file by its place
in the list of files, or a directory. -/
inductive OpenTarget where
  | input
  | file (index : Nat)
  | directory
  deriving DecidableEq, Repr

/-- What a program can do with a file that it opens, and what opening it does
to the file. -/
structure OpenMode where
  reads : Bool := false
  writes : Bool := false
  /-- Each write goes to the end of the file. -/
  appends : Bool := false
  /-- A file that is not there is made. -/
  creates : Bool := false
  /-- What the file holds is dropped. -/
  truncates : Bool := false
  deriving DecidableEq, Repr

/-- An open file, with the position of the next byte to read or write. -/
structure OpenFile where
  target : OpenTarget
  access : OpenMode
  position : Nat := 0
  deriving DecidableEq, Repr

/-- What surrounds a run. A directory is listed only if it is not the one where
the program runs. A file with no names is one that was removed: only the open
files that stand for it still reach it. -/
structure System where
  arguments : List String := ["program"]
  environment : List (String × String) := []
  files : Array (FilePlace × ByteArray) := #[]
  directories : List FilePlace := []
  input : ByteArray := .empty
  /-- The texts written to the standard error output. -/
  errorOutput : Array String := #[]
  /-- The open files, each by its descriptor. The two descriptors for output
  are never here. -/
  opened : List (Nat × OpenFile) := [(0, { target := .input, access := { reads := true } })]
  /-- The nanoseconds that the clock shows. -/
  clock : Nat := 1000000000
  /-- What the C library keeps (#2086). -/
  foreign : ForeignState := {}
  /-- The order in which its threads take turns. -/
  order : ThreadOrder := .inTurn
  /-- What the run does when two of them race. -/
  onRace : RaceRule := .stop
  deriving DecidableEq

/-! # The environment -/

/-- Whether a variable of the environment can have the name `x`. -/
def variableName (x : String) : Bool := !x.isEmpty && !x.contains '='

/-- The text of the variable `x`, if there is one. -/
def System.variable? (s : System) (x : String) : Option String := s.environment.lookup x

/-- Sets the variable `x` to `v`, unless there is one and `overwrite` does not
hold; `none` when `x` cannot name one. -/
def System.setVariable (s : System) (x v : String) (overwrite : Bool) : Option System :=
  if !variableName x then none
  else if !overwrite && (s.variable? x).isSome then some s
  else some { s with environment := (x, v) :: s.environment.filter (·.1 != x) }

/-- Removes the variable `x`, if there is one; `none` when `x` cannot name
one. -/
def System.unsetVariable (s : System) (x : String) : Option System :=
  if !variableName x then none
  else some { s with environment := s.environment.filter (·.1 != x) }

/-! # The clock -/

/-- The nanoseconds from one reading of the clock to the next. -/
def clockStep : Nat := 1000

/-- Reads the clock, which then moves on. -/
def System.readClock (s : System) : Nat × System := (s.clock, { s with clock := s.clock + clockStep })

/-- Waits for `seconds`, rounded up to nanoseconds, and not at all for a number
that is not above 0. -/
def System.wait (s : System) (seconds : Rat) : System :=
  { s with clock := s.clock + (seconds * 1000000000).ceil.toNat }

/-! # Paths -/

/-- What a path leads to. -/
inductive Entry where
  | file (index : Nat)
  | directory
  | missing
  deriving DecidableEq, Repr

/-- What the names `p` lead to. -/
def System.entry (s : System) (p : FilePlace) : Entry :=
  if p.isEmpty || s.directories.contains p then .directory
  else match s.files.findIdx? (·.1 == p) with
    | some i => .file i
    | none => .missing

/-- Follows the names `rest` from the directory `at_`, and gives the way to
what they lead to, which may be missing if only its last name is. -/
def System.follow (s : System) (at_ : FilePlace) : List String → Answer FilePlace
  | [] => .done at_
  | x :: rest =>
    match s.entry at_ with
    | .missing => .failed .noSuchFile
    | .file _ => .failed .notADirectory
    | .directory =>
      if x == "" || x == "." then s.follow at_ rest
      else if x != ".." then s.follow (at_ ++ [x]) rest
      else if at_.isEmpty then .outside "a path out of the directory of the run"
      else s.follow at_.dropLast rest

/-- The way that the text `path` names. -/
def System.resolve (s : System) (path : String) : Answer FilePlace :=
  if path.isEmpty then .failed .noSuchFile
  else if path.startsWith "/" then .outside "a path from the root of the file system"
  else s.follow [] (path.splitOn "/")

/-- What the text `path` leads to. A path that ends early at a file or at
nothing leads nowhere. -/
def System.find (s : System) (path : String) : Answer Entry :=
  match s.resolve path with
  | .done p => .done (s.entry p)
  | .failed _ => .done .missing
  | .outside what => .outside what

/-- Makes the directory `path`, and those on the way to it, where they are
missing. -/
def System.makeDirectories (s : System) (path : String) : Answer System :=
  if path.startsWith "/" then .outside "a path from the root of the file system"
  else go s [] (path.splitOn "/")
where
  /-- Makes the directories `rest` one inside the other, from `at_`. -/
  go (s : System) (at_ : FilePlace) : List String → Answer System
    | [] => .done s
    | x :: rest =>
      if x == "" || x == "." then go s at_ rest
      else if x == ".." then
        if at_.isEmpty then .outside "a path out of the directory of the run" else go s at_.dropLast rest
      else
        let p := at_ ++ [x]
        match s.entry p with
        | .directory => go s p rest
        | .file _ => .failed .notADirectory
        | .missing => go { s with directories := p :: s.directories } p rest

/-! # Open files -/

/-- The lowest number from `n` on that no open file has. -/
def System.freeDescriptor (s : System) : Nat :=
  let used := [1, 2] ++ s.opened.map (·.1)
  ((List.range (used.length + 1)).find? (!used.contains ·)).getD used.length

/-- Opens what `path` names, and gives its descriptor: the lowest number that
is free. -/
def System.openFile (s : System) (path : String) (access : OpenMode) : Answer (Nat × System) :=
  -- To make a file, only what leads to it is followed.
  let written := path.splitOn "/"
  let slash := access.creates && !path.isEmpty && written.getLast? == some ""
  match s.resolve (if slash then "/".intercalate (written.dropLast.dropLast ++ ["."]) else path) with
  | .failed e => .failed e
  | .outside what => .outside what
  | .done p =>
    let n := s.freeDescriptor
    let add (s : System) (t : OpenTarget) : Answer (Nat × System) :=
      .done (n, { s with opened := (n, { target := t, access }) :: s.opened })
    if slash then .failed .isADirectory else
    match s.entry p with
    | .directory => if access.writes || access.creates then .failed .isADirectory else add s .directory
    | .file i =>
      if access.truncates then add { s with files := s.files.modify i fun (p, _) => (p, .empty) } (.file i)
      else add s (.file i)
    | .missing =>
      if !access.creates then .failed .noSuchFile
      else add { s with files := s.files.push (p, .empty) } (.file s.files.size)

/-- Closes the descriptor `d`. -/
def System.closeFile (s : System) (d : Nat) : Answer System :=
  if (s.opened.lookup d).isNone then .failed .badDescriptor
  else .done { s with opened := s.opened.filter (·.1 != d) }

/-- The bytes that the target `t` of an open file holds. -/
def System.contents (s : System) : OpenTarget → ByteArray
  | .input => s.input
  | .file i => (s.files[i]?.map (·.2)).getD .empty
  | .directory => .empty

/-- The surroundings with the position of the open file `d` at `n`. -/
def System.moveTo (s : System) (d n : Nat) : System :=
  { s with opened := s.opened.map fun (k, f) => if k == d then (k, { f with position := n }) else (k, f) }

/-- Reads from the descriptor `d` until `size` of the bytes from its position on
says to stop, and moves the position on. -/
def System.readWith (s : System) (d : Nat) (size : ByteArray → Nat → Nat) : Answer (ByteArray × System) :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f =>
    if !f.access.reads then .failed .badDescriptor
    else if f.target == .directory then .failed .isADirectory
    else
      let bytes := s.contents f.target
      let stop := min bytes.size (f.position + size bytes f.position)
      .done (bytes.extract f.position stop, s.moveTo d (max f.position stop))

/-- Reads at most `n` bytes from the descriptor `d`: none at the end. -/
def System.read (s : System) (d n : Nat) : Answer (ByteArray × System) := s.readWith d fun _ _ => n

/-- Reads one line from the descriptor `d`, with its line feed if it has one:
nothing at the end. -/
def System.readLine (s : System) (d : Nat) : Answer (ByteArray × System) :=
  s.readWith d fun bytes i =>
    match bytes.findIdx? (· == 10) i with
    | some j => j + 1 - i
    | none => bytes.size - i

/-- Where a position is counted from. -/
inductive Whence where
  | start
  | here
  | fromEnd
  deriving DecidableEq, Repr

/-- Moves the position of the descriptor `d`, which may go past the end but not
before the start, and gives it. -/
def System.seek (s : System) (d : Nat) (offset : Int) (whence : Whence) : Answer (Nat × System) :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f =>
    match f.target with
    | .input => .outside "a move in standard input"
    | .directory => .outside "a move in a directory"
    | .file _ =>
      let base : Nat := match whence with
        | .start => 0
        | .here => f.position
        | .fromEnd => (s.contents f.target).size
      let n := base + offset
      if n < 0 then .failed .invalidArgument else .done (n.toNat, s.moveTo d n.toNat)

/-- Puts `new` into `old` at the position `n`, after zeros if `old` is
shorter. -/
def overwrite (old new : ByteArray) (n : Nat) : ByteArray :=
  let old := if old.size < n then old ++ ⟨Array.replicate (n - old.size) 0⟩ else old
  new.copySlice 0 old n new.size

/-- Writes `bytes` to the descriptor `d` of a file. -/
def System.write (s : System) (d : Nat) (bytes : ByteArray) : Answer System :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f =>
    match f.access.writes, f.target with
    | true, .file i =>
      let n := if f.access.appends then (s.contents f.target).size else f.position
      let s := { s with files := s.files.modify i fun (p, old) => (p, overwrite old bytes n) }
      .done (s.moveTo d (n + bytes.size))
    | _, _ => .failed .badDescriptor

end MojoGrimoire.Core
