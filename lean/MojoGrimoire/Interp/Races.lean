import Std.Data.HashSet
import MojoGrimoire.Interp.Value

/-!
Which accesses of two threads to one place race (#2069). Two of them do when
they are of different threads, one of them writes, not both are operations of
an atomic value, and nothing says that one comes before the other.

What says so are times. Each thread counts its own steps that others can wait
for, and holds the times of the other threads that it knows to be past. The
start and the end of a thread hand its times on, and so does an atomic value,
from an operation that releases to one that acquires. An access of a thread
to a place then comes before what another thread does that knows its time. So
a race is found whichever of the two accesses comes first in the run.

A place is marked with the last times that each thread read and wrote it. Only
places are marked that another thread can reach: those from before the first
thread was made, and those that a pointer leads to.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- A time of each thread, by its number; 0 for one that is not listed. -/
abbrev Times := List (Nat × Nat)

namespace Times

/-- The time of the thread `t`. -/
def at_ (c : Times) (t : Nat) : Nat := (c.lookup t).getD 0

/-- The times `c` with the time of the thread `t` at least `n`. -/
def raise (t n : Nat) : Times → Times
  | [] => [(t, n)]
  | (u, m) :: c => if u == t then (u, max m n) :: c else (u, m) :: raise t n c

/-- The later of the two times of each thread. -/
def join (c d : Times) : Times := d.foldl (fun c (t, n) => c.raise t n) c

/-- A thread other than `self` with a time that `known` does not reach. -/
def after? (c known : Times) (self : Nat) : Option Nat :=
  (c.find? fun (t, n) => t != self && known.at_ t < n).map (·.1)

end Times

/-- What an access does to a place. -/
inductive AccessKind where
  | read
  | write
  /-- An operation of an atomic value that only reads it. -/
  | atomicRead
  | atomicWrite
  deriving DecidableEq, Repr

/-- Whether an access of the kind `a` and one of the kind `b` can race. -/
def AccessKind.conflicts : AccessKind → AccessKind → Bool
  | .read, b => b == .write || b == .atomicWrite
  | .atomicRead, b => b == .write
  | .write, _ => true
  | .atomicWrite, b => b == .read || b == .write

/-- The last times of the accesses to a place, by their kind. -/
structure Marks where
  reads : Times := []
  writes : Times := []
  atomicReads : Times := []
  atomicWrites : Times := []

namespace Marks

/-- The times of the accesses of the kind `k`. -/
def times (m : Marks) : AccessKind → Times
  | .read => m.reads
  | .write => m.writes
  | .atomicRead => m.atomicReads
  | .atomicWrite => m.atomicWrites

/-- The marks with an access of the kind `k` by the thread `t` at its time `n`. -/
def add (m : Marks) (k : AccessKind) (t n : Nat) : Marks :=
  match k with
  | .read => { m with reads := m.reads.raise t n }
  | .write => { m with writes := m.writes.raise t n }
  | .atomicRead => { m with atomicReads := m.atomicReads.raise t n }
  | .atomicWrite => { m with atomicWrites := m.atomicWrites.raise t n }

/-- An access among those marked that races with one of the kind `k` by the
thread `self`, which knows the times `known`: its kind and its thread. -/
def race? (m : Marks) (k : AccessKind) (self : Nat) (known : Times) : Option (AccessKind × Nat) :=
  [AccessKind.write, .atomicWrite, .read, .atomicRead].findSome? fun other =>
    if k.conflicts other then ((m.times other).after? known self).map (other, ·) else none

end Marks

/-- What is known of the accesses to a place: those to all of it, those to
where a list or a text keeps its length and its elements but not to these,
and those to a part of it. -/
structure PlaceMarks where
  whole : Marks := {}
  header : Marks := {}
  parts : Marks := {}

instance : Hashable Step where
  hash
    | .field f => hash f
    | .elem i => mixHash 1 (hash i)
    | .listLength _ => 2
    | .bytes w => mixHash 3 (hash w.offset)

/-- What the machine knows of the accesses of threads, once there is more than
one. -/
structure Races where
  /-- The number of the thread that runs. -/
  self : Nat := 0
  /-- How many threads there have been. -/
  count : Nat := 1
  /-- The times that each thread knows, its own among them. -/
  known : Std.HashMap Nat Times := {}
  /-- The number of the thread whose result comes to a location. -/
  results : Std.HashMap Nat Nat := {}
  /-- The locations below this one are from before the first thread. -/
  old : Nat := 0
  /-- The later locations that a pointer leads to. -/
  reachable : Std.HashSet Nat := {}
  marks : Std.HashMap (Nat × List Step) PlaceMarks := {}
  /-- The times that the last release of an atomic value has handed on to it. -/
  released : Std.HashMap (Nat × List Step) Times := {}
  /-- The place of the operation of an atomic value that is under way. -/
  atomic : Option Ref := none
  /-- Whether the place of the next access is that of such an operation, which
  begins there. -/
  begins : Bool := false
  /-- What relaxed operations of each thread have read, for a later fence. -/
  seen : Std.HashMap Nat Times := {}
  /-- What each thread knew at its last fence that releases. -/
  fenced : Std.HashMap Nat Times := {}

/-- Two accesses that race: what each does, by which thread, and where. -/
structure Race where
  first : AccessKind
  firstThread : Nat
  second : AccessKind
  secondThread : Nat
  place : Ref
  deriving DecidableEq, Repr

namespace Races

/-- The times that the thread that runs knows. -/
def now (s : Races) : Times := s.known.getD s.self [(s.self, 1)]

/-- Starts to look for races, as the first thread is about to be made, when
there are `old` locations. -/
def begin (old : Nat) : Races := { old, known := .ofList [(0, [(0, 1)])] }

/-- The time of the thread that runs goes on by one, so that what it does from
here on is not among what it has handed on. -/
def tick (s : Races) : Races :=
  { s with known := s.known.insert s.self (s.now.raise s.self (s.now.at_ s.self + 1)) }

/-- The thread that runs learns the times `c`. -/
def learn (s : Races) (c : Times) : Races := { s with known := s.known.insert s.self (s.now.join c) }

/-- A thread is made whose result comes to the location `result`: it knows
what its maker does. -/
def start (s : Races) (result : Nat) : Races :=
  let t := s.count
  tick { s with count := t + 1, known := s.known.insert t (s.now.raise t 1), results := s.results.insert result t }

/-- The thread that runs has waited for the end of the one whose result comes
to the location `result`, and knows what that one knew. -/
def ended (s : Races) (result : Nat) : Races :=
  match s.results[result]? with
  | some t => s.learn (s.known.getD t [])
  | none => s

/-- Whether another thread can reach the location `loc`. -/
def tracks (s : Races) (loc : Nat) : Bool := loc < s.old || s.reachable.contains loc

/-- The path as marks know it: up to where it leads to the length of a list,
or into bytes, and whether it does the first. -/
def markedPath : List Step → List Step × Bool
  | [] => ([], false)
  | .listLength _ :: _ => ([], true)
  | .bytes _ :: _ => ([], false)
  | s :: path => let (p, header) := markedPath path; (s :: p, header)

/-- The paths of the numbers that an access through the path `path` reaches:
those that hold the bytes, when it leads to a value made of bytes or to a part of one. -/
def reachedPaths : List Step → List (List Step)
  | [] => [[]]
  | .bytes w :: path =>
    let inside := path.filterMap fun
      | .field f => some (.inl f)
      | .elem i => some (.inr i)
      | _ => none
    (w.piecesAt inside).map (·.steps)
  | s :: path => (reachedPaths path).map (s :: ·)

/-- Marks the access of the kind `k` to the place that `path` leads to at the
location `loc`, or to its length and where its elements are when `header`
holds, and gives an earlier access that races with it. -/
def mark (s : Races) (loc : Nat) (path : List Step) (k : AccessKind) (header : Bool) :
    Option (AccessKind × Nat) × Races :=
  let known := s.now
  let time := known.at_ s.self
  let race (m : Marks) := m.race? k s.self known
  -- The places that hold this one.
  let (outer, marks) := (List.range path.length).foldl (init := (none, s.marks)) fun (found, marks) n =>
    let key := (loc, path.take n)
    let m := marks.getD key {}
    (found <|> race m.whole, marks.insert key { m with parts := m.parts.add k s.self time })
  let m := marks.getD (loc, path) {}
  let here := race m.whole <|> race m.header <|> (if header then none else race m.parts)
  let m := if header then { m with header := m.header.add k s.self time }
    else { m with whole := m.whole.add k s.self time }
  (outer <|> here, { s with marks := marks.insert (loc, path) m })

/-- Whether the place `r` is that of the atomic operation under way, or a part
of it. -/
def isAtomic (s : Races) (r : Ref) : Bool :=
  s.atomic.any fun a => a.loc == r.loc && a.path.isPrefixOf r.path

/-- Notes an access of the thread that runs (`mark`), and gives the race that
it makes. The accesses that an operation of an atomic value makes to it are
that operation, which is noted once. A value made of bytes has no length of its own. -/
def access (s : Races) (r : Ref) (k : AccessKind) (header : Bool) : Option Race × Races :=
  if s.begins then (none, { s with atomic := some r }) else
  if !s.tracks r.loc || s.isAtomic r || (header && r.throughBytes) then (none, s) else
  let header := header || (markedPath r.path).2
  let paths := if r.throughBytes then reachedPaths r.path else [(markedPath r.path).1]
  paths.foldl (init := (none, s)) fun (found, s) path =>
    let (race, s) := s.mark r.loc path k header
    (found <|> race.map fun (first, t) => ⟨first, t, k, s.self, r⟩, s)

/-- What an operation of an atomic value does with the times it finds there:
an acquiring one learns them, and a relaxed one keeps them for a fence. -/
def acquire (s : Races) (r : Ref) (acquires : Bool) : Races :=
  let c := s.released.getD (r.loc, r.path) []
  if acquires then s.learn c else { s with seen := s.seen.insert s.self ((s.seen.getD s.self []).join c) }

/-- What an operation that writes the atomic value at `r` hands on: all that
its thread knows when it releases, or else what the thread knew at its last
fence that releases. One that has read the value too hands on what it found. -/
def release (s : Races) (r : Ref) (releases reads : Bool) : Races :=
  let found := if reads then s.released.getD (r.loc, r.path) [] else []
  let given := if releases then s.now else s.fenced.getD s.self []
  let s := { s with released := s.released.insert (r.loc, r.path) (found.join given) }
  if releases then s.tick else s

/-- A fence. One that acquires learns what relaxed operations before it have
read; one that releases lets those after it hand on what is known here. -/
def fence (s : Races) (acquires releases : Bool) : Races :=
  let s := if acquires then s.learn (s.seen.getD s.self []) else s
  if releases then tick { s with fenced := s.fenced.insert s.self s.now } else s

end Races

/-- What a race is, as the error that it makes says it. -/
def Race.text (r : Race) : String :=
  let does : AccessKind → String
    | .read => "reads"
    | .write => "writes"
    | .atomicRead => "reads as an atomic value"
    | .atomicWrite => "writes as an atomic value"
  let steps := r.place.path.map fun
    | .field f => "." ++ f
    | .elem i => s!"[{i}]"
    | .listLength _ => ".length"
    | .bytes w => s!".bytes[{w.offset}]"
  s!"thread {r.secondThread} {does r.second} what thread {r.firstThread} {does r.first}, at location {r.place.loc}" ++
    String.join steps

end MojoGrimoire.Interp
