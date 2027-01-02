import MojoGrimoire.Core.FloatOps
import MojoGrimoire.Core.ForeignState
import MojoGrimoire.Core.Philox
import MojoGrimoire.Core.Pipes
import MojoGrimoire.Core.SystemPlaces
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
library's own functions are made of them. A path leads from the working
directory, which is at first the one where the program starts. The root of the
file system has the directories that every system has, and what is in them is
outside the subset, since nothing here says what is there. Known are the one
for temporary files, and the devices `/dev/null` and `/dev/stdin`.
-/

namespace MojoGrimoire.Core

/-- The ways an operation on a file fails. -/
inductive FileError where
  | notPermitted
  | noSuchFile
  | badDescriptor
  | notADirectory
  | isADirectory
  | invalidArgument
  | alreadyThere
  | notEmpty
  | tooManyLinks
  | cannotSeek
  | noAccess
  | brokenPipe
  deriving DecidableEq, Repr

/-- The number that the system gives the error, which C calls `errno`. -/
def FileError.number : FileError → Nat
  | .notPermitted => 1
  | .noSuchFile => 2
  | .badDescriptor => 9
  | .notADirectory => 20
  | .isADirectory => 21
  | .invalidArgument => 22
  | .alreadyThere => 17
  | .notEmpty => 39
  | .tooManyLinks => 40
  | .cannotSeek => 29
  | .noAccess => 13
  | .brokenPipe => 32

/-- What an operation gives: a result, an error, or nothing where the answer
depends on what the model does not know. -/
inductive Answer (α : Type) where
  | done (a : α)
  | failed (e : FileError)
  | outside (what : String)
  deriving DecidableEq, Repr

/-- Steps that each may fail, one after the other: the first that gives no
result ends them. -/
instance instMonadAnswer : Monad Answer where
  pure := .done
  bind a f := match a with
    | .done a => f a
    | .failed e => .failed e
    | .outside what => .outside what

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
  /-- A file that is there already is an error, where one would be made. -/
  exclusive : Bool := false
  /-- Only a directory is opened. -/
  directory : Bool := false
  /-- A link at the end of the path is an error. -/
  noFollow : Bool := false
  /-- The descriptor stands for the name alone: nothing is read, written or moved. -/
  nameOnly : Bool := false
  /-- Another program that takes the place of this one does not get the descriptor. -/
  closesOnExec : Bool := false
  deriving DecidableEq, Repr

/-- An open file, as one of its descriptors has it, with the position of the next byte to
read or write. The descriptors with the same `share` are copies of one another: they
have the position and what the program may do in common. -/
structure OpenFile where
  target : OpenTarget
  access : OpenMode
  position : Nat := 0
  share : Nat
  deriving DecidableEq, Repr

/-- The open files with which every run starts: standard input and the two outputs. -/
def standardStreams : List (Nat × OpenFile) :=
  [(1, { target := .output 1, access := { writes := true }, share := 1 }),
   (0, { target := .input, access := { reads := true }, share := 0 }),
   (2, { target := .output 2, access := { writes := true }, share := 2 })]

/-- What surrounds a run. A directory is listed only if it is neither the one
where the program starts nor that for temporary files. A file with no names is
one that was removed: only the open files that stand for it still reach it. -/
structure System where
  arguments : List String := ["program"]
  environment : List (String × String) := []
  /-- `LD_LIBRARY_PATH` as it was at the start: where the libraries are that are opened by name (#2506). -/
  libraryPath : String := (environment.lookup "LD_LIBRARY_PATH").getD ""
  files : Array (FilePlace × ByteArray) := #[]
  directories : List FilePlace := []
  /-- The files that have more than one name, by each further name. -/
  names : List (FilePlace × Nat) := []
  /-- The links, each with the path that it holds. -/
  links : List (FilePlace × String) := []
  /-- The rights to the directories that were not made with the usual ones. -/
  rights : List (FilePlace × Nat) := []
  /-- The path of the directory where the program starts. -/
  home : String := "/program"
  /-- The working directory, which paths lead from. -/
  current : FilePlace := []
  input : ByteArray := .empty
  /-- The texts written to the standard error output. -/
  errorOutput : Array String := #[]
  /-- The open files, each by its descriptor. -/
  opened : List (Nat × OpenFile) := standardStreams
  /-- The first bytes of a character that a program has written to an output,
  by its number, until the others come. -/
  unfinished : List (Nat × ByteArray) := []
  /-- The nanoseconds that the clock shows. -/
  clock : Nat := 1000000000
  /-- The generator of random numbers that the program shares. -/
  random : SharedRandom := {}
  pipes : Array Pipe := #[]
  /-- The files that a program has in its memory too, where a change would show. -/
  mapped : List Nat := []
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

/-- What a path leads to. A link holds a path of its own, and a device is what
opening it gives. -/
inductive Entry where
  | file (index : Nat)
  | device (target : OpenTarget)
  | directory
  | link (target : String)
  | missing
  deriving DecidableEq, Repr

/-- What opening `/dev/stdin` gives: what has the descriptor 0 now, if anything has. -/
def System.standardInput (s : System) : Entry :=
  match ((s.opened.lookup 0).map (·.target) : Option OpenTarget) with
  | none => .missing
  | some (.file i) => .file i
  | some (.directory _) => .directory
  | some t => .device t

/-- What the names `p` lead to. -/
def System.entry (s : System) (p : FilePlace) : Entry :=
  if outermost p || p == devicePlace || s.directories.contains p then .directory
  else if let some t := device? p then if t == .input then s.standardInput else .device t
  else match s.links.lookup p, s.files.findIdx? (·.1 == p), s.names.lookup p with
    | some target, _, _ => .link target
    | _, some i, _ | _, _, some i => .file i
    | _, _, _ => .missing

/-- Where the path `path` starts, seen from the directory `at_`, and the names
that follow. -/
def System.start (s : System) (at_ : FilePlace) (path : String) : Answer (FilePlace × List String) :=
  if !path.startsWith "/" then .done (at_, path.splitOn "/")
  else if path == s.home || path.startsWith (s.home ++ "/") then
    .done ([], (path.drop s.home.length).toString.splitOn "/")
  else if path == temporaryRoot || path.startsWith (temporaryRoot ++ "/") then
    .done ([temporaryRoot], (path.drop temporaryRoot.length).toString.splitOn "/")
  else .done ([rootName], path.splitOn "/")

/-- Follows the names `rest` from the directory `at_`, and gives the way to
what they lead to, which may be missing if only its last name is. For a link,
`next` goes on with the names that it holds and those after it. If the last
name is a link, that is so only if `last` holds. -/
def System.walk (s : System) (last : Bool) (next : FilePlace → List String → Answer FilePlace)
    (at_ : FilePlace) : List String → Answer FilePlace
  | [] => .done at_
  | x :: rest =>
    match s.entry at_ with
    | .missing => .failed .noSuchFile
    | .file _ | .link _ | .device _ => .failed .notADirectory
    | .directory =>
      if x == "" || x == "." then s.walk last next at_ rest
      else if x == ".." then
        if outermost at_ then .outside "a path out of the directory of the run"
        else s.walk last next at_.dropLast rest
      -- What the root has is not known, but for the devices.
      else if inRoot at_ && at_ ++ [x] != devicePlace && (device? (at_ ++ [x])).isNone &&
          (at_.length > 1 || rootNames.contains x || s.home.startsWith ("/" ++ x)) then
        .outside "a path from the root of the file system"
      else match s.entry (at_ ++ [x]) with
        | .link target =>
          if rest.isEmpty && !last then .done (at_ ++ [x]) else do
            let (base, names) ← s.start at_ target
            next base (names ++ rest)
        | _ => s.walk last next (at_ ++ [x]) rest

/-- Follows the names from a directory (`System.walk`) through fewer than so
many links. -/
def System.follow (s : System) (last : Bool) : Nat → FilePlace → List String → Answer FilePlace
  | 0 => fun _ _ => .failed .tooManyLinks
  | n + 1 => s.walk last (s.follow last n)

/-- The number of links from which on a path has too many. -/
def maxLinks : Nat := 41

/-- The way that the text `path` names. If it leads to a link, that is where
the link leads, unless `last` does not hold. -/
def System.resolve (s : System) (path : String) (last : Bool := true) : Answer FilePlace := do
  if path.isEmpty then .failed .noSuchFile
  let (base, names) ← s.start s.current path
  s.follow last maxLinks base names

/-- What the text `path` leads to. A path that ends early at a file or at
nothing leads nowhere. -/
def System.find (s : System) (path : String) (last : Bool := true) : Answer Entry :=
  match s.resolve path last with
  | .done p => .done (s.entry p)
  | .failed _ => .done .missing
  | .outside what => .outside what

/-- Makes the directory `path`, and those on the way to it, where they are
missing, up to the first that cannot be made. -/
def System.makeDirectories (s : System) (path : String) : Answer System := do
  let (base, names) ← s.start s.current path
  go s base names
where
  /-- Makes the directories `rest` one inside the other, from `at_`. -/
  go (s : System) (at_ : FilePlace) : List String → Answer System
    | [] => .done s
    | x :: rest =>
      match s.follow true maxLinks at_ [x] with
      | .outside what => .outside what
      | .failed _ => .done s
      | .done p =>
        match s.entry p with
        | .directory => go s p rest
        | .file _ | .link _ | .device _ => .done s
        | .missing =>
          if inRoot p then .outside "a new name in the root of the file system"
          else if p == at_ ++ [x] then go { s with directories := p :: s.directories } p rest else .done s

end MojoGrimoire.Core
