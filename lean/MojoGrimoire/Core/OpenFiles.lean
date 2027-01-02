import MojoGrimoire.Core.System

/-!
Open files and their descriptors (#1907, #2509): how a program opens, copies and closes them, and
what it reads and writes through them.
-/

namespace MojoGrimoire.Core

/-- The lowest number from `least` on that no open file has. -/
def System.freeDescriptor (s : System) (least : Nat := 0) : Nat :=
  let used := s.opened.map (·.1)
  (((List.range (used.length + 1)).map (· + least)).find? (!used.contains ·)).getD least

/-- The surroundings with one more open file, on `target`, and its descriptor. -/
def System.addOpen (s : System) (target : OpenTarget) (access : OpenMode) (position : Nat := 0) : Nat × System :=
  let n := s.freeDescriptor
  let share := s.opened.foldl (fun k (_, f) => max k (f.share + 1)) 0
  (n, { s with opened := (n, { target, access, position, share }) :: s.opened })

/-- If the path `path`, seen from the directory `at_`, or the link that it leads
to ends in `/`, where that path or that of the link starts and its names without
the last. It asks for a directory. It goes through no more links than `fuel`. -/
def System.asksDirectory (s : System) (at_ : FilePlace) (path : String) :
    Nat → Option (Answer (FilePlace × List String))
  | 0 => none
  | fuel + 1 =>
    if path.endsWith "/" then some do
      let (base, names) ← s.start at_ path
      return (base, names.dropLast.dropLast)
    else do
      let .done (base, names) := s.start at_ path | none
      let .done p := s.follow false maxLinks base names | none
      let .link target := s.entry p | none
      s.asksDirectory p.dropLast target fuel

/-- Opens what `path` names, and gives its descriptor: the lowest number that
is free. A file cannot be made by a path that asks for a directory, once what
leads to it is followed, nor by an opening that takes only a directory. -/
def System.openFile (s : System) (path : String) (access : OpenMode) : Answer (Nat × System) := do
  if access.creates && access.directory then .failed .invalidArgument
  if access.creates then
    if let some around := s.asksDirectory s.current path maxLinks then
      let (base, names) ← around
      let _ ← s.follow true maxLinks base (names ++ ["."])
      .failed .isADirectory
  let p ← s.resolve path (!(access.creates && access.exclusive) && !access.noFollow)
  let add (s : System) (t : OpenTarget) : Answer (Nat × System) :=
    let position := if t == .input then ((s.opened.find? (·.2.target == .input)).map (·.2.position)).getD 0 else 0
    .done (s.addOpen t access position)
  let found := s.entry p
  if access.creates && access.exclusive && found != .missing then .failed .alreadyThere
  if access.directory && !(found matches .directory | .missing) then .failed .notADirectory
  match found with
  | .directory =>
    if access.writes || access.creates || access.truncates then .failed .isADirectory
    else if device? p == some .input then
      add s (((s.opened.lookup 0).map (·.target)).getD (.directory p))
    else add s (.directory p)
  | .link _ => if access.nameOnly then .outside "a descriptor of a link" else .failed .tooManyLinks
  | .device (.pipe k _) =>
    if access.reads == access.writes then .outside "a pipe that is opened to read from and to write to"
    else add s (.pipe k access.reads)
  | .device t => add s t
  | .file i =>
    if access.truncates && s.mapped.contains i then .outside "a change of a file that is in memory too"
    else if access.truncates then add { s with files := s.files.modify i fun (p, _) => (p, .empty) } (.file i)
    else add s (.file i)
  | .missing =>
    if !access.creates then .failed .noSuchFile
    else if inRoot p then .outside "a new name in the root of the file system"
    else add { s with files := s.files.push (p, .empty) } (.file s.files.size)

/-- Closes the descriptor `d`. -/
def System.closeFile (s : System) (d : Nat) : Answer System :=
  if (s.opened.lookup d).isNone then .failed .badDescriptor
  else .done { s with opened := s.opened.filter (·.1 != d) }

/-- The surroundings where `n` is a copy of the descriptor `d`, in the place of what `n` was. -/
def System.copyTo (s : System) (d n : Nat) (closesOnExec : Bool) : Answer System :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f => .done { s with
      opened := (n, { f with access := { f.access with closesOnExec } }) :: s.opened.filter (·.1 != n) }

/-- A copy of the descriptor `d` with a number of its own, the lowest free one from `least` on. -/
def System.duplicate (s : System) (d least : Nat) (closesOnExec : Bool) : Answer (Nat × System) := do
  let n := s.freeDescriptor least
  return (n, ← s.copyTo d n closesOnExec)

/-- Makes a pipe, and gives its two descriptors, the one to read from first. The arguments say
which of them another program does not get. -/
def System.makePipe (s : System) (first second : Bool) : (Nat × Nat) × System :=
  let k := s.pipes.size
  let (one, s) := { s with pipes := s.pipes.push {} }.addOpen (.pipe k true) { reads := true, closesOnExec := first }
  let (other, s) := s.addOpen (.pipe k false) { writes := true, closesOnExec := second }
  ((one, other), s)

/-- Makes the directory that the descriptor `d` stands for the working directory. -/
def System.enterDirectory (s : System) (d : Nat) : Answer System :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f => match f.target with
    | .directory p => .done { s with current := p }
    | _ => .failed .notADirectory

/-- The bytes that the target `t` of an open file holds. -/
def System.contents (s : System) : OpenTarget → ByteArray
  | .input => s.input
  | .file i => (s.files[i]?.map (·.2)).getD .empty
  | .directory _ | .null | .output _ => .empty
  | .pipe k _ => ((s.pipes[k]?).map (·.held)).getD .empty

/-- The surroundings with `change` made to the open file of `d`, for each descriptor that shares
it. All that reads standard input shares it. -/
def System.changeOpen (s : System) (d : Nat) (change : OpenFile → OpenFile) : System :=
  match s.opened.lookup d with
  | none => s
  | some f => { s with opened := s.opened.map fun (k, g) =>
      (k, if g.share == f.share || f.target == .input && g.target == .input then change g else g) }

/-- The surroundings with the position of the open file `d` at `n`. -/
def System.moveTo (s : System) (d n : Nat) : System := s.changeOpen d ({ · with position := n })

/-- Reads from the descriptor `d` as many bytes as `size` says of the bytes that it holds and its
position, or all up to the end for none, and moves the position on. -/
def System.readWith (s : System) (d : Nat) (size : ByteArray → Nat → Option Nat) : Answer (ByteArray × System) :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f =>
    if !f.access.reads then .failed .badDescriptor
    else
      let bytes := s.contents f.target
      let start := if f.target matches .pipe .. then 0 else f.position
      let asked := size bytes start
      let stop := min bytes.size (start + asked.getD bytes.size)
      match f.target with
      | .directory _ => .failed .isADirectory
      | .pipe k _ =>
        -- The end of a pipe comes once nobody can write to it.
        if (asked.isNone || bytes.isEmpty && asked != some 0) && s.opened.any (·.2.target == .pipe k false) then
          .outside "a wait for what nobody writes to a pipe"
        else .done (bytes.extract 0 stop, { s with pipes := s.pipes.modify k (·.drop stop) })
      | _ => .done (bytes.extract start stop, s.moveTo d (max start stop))

/-- Reads at most `n` bytes from the descriptor `d`: none at the end. -/
def System.read (s : System) (d n : Nat) : Answer (ByteArray × System) := s.readWith d fun _ _ => some n

/-- Reads one line from the descriptor `d`, with its line feed if it has one:
nothing at the end. -/
def System.readLine (s : System) (d : Nat) : Answer (ByteArray × System) :=
  s.readWith d fun bytes i => (bytes.findIdx? (· == 10) i).map (· + 1 - i)

/-- Where a position is counted from. -/
inductive Whence where
  | start
  | here
  | fromEnd
  deriving DecidableEq, Repr

/-- Moves the position of the descriptor `d`, which may go past the end but not
before the start, and gives it. Standard input and a pipe have no position, and that in
`/dev/null` is always 0. What the outputs of the program are is not known. -/
def System.seek (s : System) (d : Nat) (offset : Int) (whence : Whence) : Answer (Nat × System) :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f =>
    if f.access.nameOnly then .failed .badDescriptor else
    match f.target with
    | .input | .pipe .. => .failed .cannotSeek
    | .null => .done (0, s)
    | .output _ => .outside "a move in standard output or error"
    | .file _ | .directory _ =>
      if f.target matches .directory _ && whence == .fromEnd then .outside "the end of a directory" else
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

/-- Writes `bytes` to the descriptor `d` of a file or a pipe. No bytes change nothing, and what
goes to `/dev/null` is lost. What goes to an output is no part of the surroundings. -/
def System.write (s : System) (d : Nat) (bytes : ByteArray) : Answer System :=
  match s.opened.lookup d with
  | none => .failed .badDescriptor
  | some f =>
    if !f.access.writes then .failed .badDescriptor
    else if bytes.isEmpty then .done s
    else match f.target with
    | .null | .output _ => .done s
    | .pipe k _ =>
      if !s.opened.any (·.2.target == .pipe k true) then .failed .brokenPipe
      else match (s.pipes[k]?).bind (·.put bytes) with
      | some pipe => .done { s with pipes := s.pipes.modify k fun _ => pipe }
      | none => .outside "a wait for room in a pipe"
    | .file i =>
      if s.mapped.contains i then .outside "a change of a file that is in memory too" else
      let n := if f.access.appends then (s.contents f.target).size else f.position
      let s := { s with files := s.files.modify i fun (p, old) => (p, overwrite old bytes n) }
      .done (s.moveTo d (n + bytes.size))
    | .input => .outside "a write to standard input"
    | .directory _ => .failed .badDescriptor

/-- What `print` with `flush=True` does to the file of the descriptor `d`, which is open for writing: it
appends from then on, and its position moves to the end (#2509). -/
def System.flushFile (s : System) (d : Nat) : System :=
  match s.opened.lookup d with
  | some { target := .file i, access, .. } =>
    if !access.writes || access.appends then s
    else (s.changeOpen d fun f => { f with access := { f.access with appends := true } }).moveTo d (s.contents (.file i)).size
  | _ => s

end MojoGrimoire.Core
